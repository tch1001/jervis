/-
  LCC — Lean C Compiler
  Port of CompCert `backend/RTLgen.v`.

  Translation from CminorSel expression trees and structured statements to
  RTL control-flow graphs.  The proof-carrying state/error monad mirrors the
  Coq development: successful computations return both a new state and a
  proof that code and fresh-name supplies only grow.
-/
import LCC.Backend.CminorSel
import LCC.Backend.RTL

namespace LCC
namespace RTLgen

open CminorSel

/-! ## Translation environments and state -/

/-- `RTLgen.mapping`. -/
structure mapping : Type where
  map_vars : PTree.t reg
  map_letvars : List reg

/-- `RTLgen.state`. -/
structure state : Type where
  st_nextreg : Pos
  st_nextnode : Pos
  st_code : RTL.code
  st_wf : ∀ pc, Pos.lt pc st_nextnode ∨ PTree.get pc st_code = none

/-- `RTLgen.state_incr`. -/
inductive state_incr : state → state → Prop where
  | intro (s₁ s₂ : state)
      (hnode : Pos.le s₁.st_nextnode s₂.st_nextnode)
      (hreg : Pos.le s₁.st_nextreg s₂.st_nextreg)
      (hcode : ∀ pc, PTree.get pc s₁.st_code = none ∨
        PTree.get pc s₂.st_code = PTree.get pc s₁.st_code) :
      state_incr s₁ s₂

/-- `RTLgen.state_incr_refl`. -/
theorem state_incr_refl (s : state) : state_incr s s :=
  .intro s s (Pos.le_refl _) (Pos.le_refl _) (fun _ => Or.inr rfl)

/-- `RTLgen.state_incr_trans`. -/
theorem state_incr_trans {s₁ s₂ s₃ : state}
    (h₁₂ : state_incr s₁ s₂) (h₂₃ : state_incr s₂ s₃) :
    state_incr s₁ s₃ := by
  cases h₁₂ with
  | intro hn₁ hr₁ hc₁ =>
      cases h₂₃ with
      | intro hn₂ hr₂ hc₂ =>
          refine .intro s₁ s₃ (Pos.le_trans hn₁ hn₂)
            (Pos.le_trans hr₁ hr₂) ?_
          intro pc
          rcases hc₁ pc with hnone | heq
          · exact Or.inl hnone
          · rcases hc₂ pc with hnone | heq₂
            · rw [heq] at hnone
              exact Or.inl hnone
            · exact Or.inr (heq₂.trans heq)

/-! ## Proof-carrying state and error monad -/

/-- `RTLgen.res`. -/
inductive res (A : Type u) (s : state) : Type u where
  | Error (msg : Errmsg)
  | OK (value : A) (state' : state) (incr : state_incr s state')

/-- `RTLgen.mon`. -/
abbrev mon (A : Type u) := ∀ s : state, res A s

/-- `RTLgen.ret`. -/
def ret (x : A) : mon A := fun s => .OK x s (state_incr_refl s)

/-- `RTLgen.error`. -/
def error (msg : Errmsg) : mon A := fun _ => .Error msg

/-- `RTLgen.bind`. -/
def bind (f : mon A) (g : A → mon B) : mon B := fun s =>
  match f s with
  | .Error msg => .Error msg
  | .OK a s' h₁ =>
      match g a s' with
      | .Error msg => .Error msg
      | .OK b s'' h₂ => .OK b s'' (state_incr_trans h₁ h₂)

/-- `RTLgen.bind2`. -/
def bind2 (f : mon (A × B)) (g : A → B → mon C) : mon C :=
  bind f fun xy => g xy.1 xy.2

/-- `RTLgen.handle_error`. -/
def handle_error (f g : mon A) : mon A := fun s =>
  match f s with
  | .OK a s' h => .OK a s' h
  | .Error _ => g s

/-! ## Primitive state operations -/

private theorem init_state_wf (pc : Pos) :
    Pos.lt pc .xH ∨ PTree.get pc (PTree.empty RTL.Instruction) = none := by
  right
  exact PTree.gempty RTL.Instruction pc

/-- `RTLgen.init_state`. -/
def init_state : state := ⟨.xH, .xH, PTree.empty RTL.Instruction, init_state_wf⟩

private theorem add_instr_wf (s : state) (i : RTL.Instruction) (pc : Pos) :
    Pos.lt pc s.st_nextnode.succ ∨
      PTree.get pc (PTree.set s.st_nextnode i s.st_code) = none := by
  by_cases hpc : pc = s.st_nextnode
  · subst pc
    exact Or.inl (Pos.lt_succ _)
  · rw [PTree.gso _ _ _ _ hpc]
    rcases s.st_wf pc with hlt | hnone
    · exact Or.inl (Pos.lt_trans_succ hlt)
    · exact Or.inr hnone

private theorem add_instr_incr (s : state) (i : RTL.Instruction) :
    state_incr s
      ⟨s.st_nextreg, s.st_nextnode.succ,
        PTree.set s.st_nextnode i s.st_code, add_instr_wf s i⟩ := by
  refine .intro _ _ (Pos.le_succ _) (Pos.le_refl _) ?_
  intro pc
  rcases s.st_wf pc with hlt | hnone
  · right
    rw [PTree.gso]
    exact Pos.lt_ne hlt
  · exact Or.inl hnone

/-- `RTLgen.add_instr`. -/
def add_instr (i : RTL.Instruction) : mon RTL.node := fun s =>
  let n := s.st_nextnode
  .OK n
    ⟨s.st_nextreg, n.succ, PTree.set n i s.st_code, add_instr_wf s i⟩
    (add_instr_incr s i)

private theorem reserve_instr_wf (s : state) (pc : Pos) :
    Pos.lt pc s.st_nextnode.succ ∨ PTree.get pc s.st_code = none := by
  rcases s.st_wf pc with hlt | hnone
  · exact Or.inl (Pos.lt_trans_succ hlt)
  · exact Or.inr hnone

private theorem reserve_instr_incr (s : state) :
    state_incr s
      ⟨s.st_nextreg, s.st_nextnode.succ, s.st_code, reserve_instr_wf s⟩ :=
  .intro _ _ (Pos.le_succ _) (Pos.le_refl _) (fun _ => Or.inr rfl)

/-- `RTLgen.reserve_instr`. -/
def reserve_instr : mon RTL.node := fun s =>
  .OK s.st_nextnode
    ⟨s.st_nextreg, s.st_nextnode.succ, s.st_code, reserve_instr_wf s⟩
    (reserve_instr_incr s)

private theorem update_instr_wf (s : state) (n : RTL.node)
    (i : RTL.Instruction) (hlt : Pos.lt n s.st_nextnode) (pc : Pos) :
    Pos.lt pc s.st_nextnode ∨
      PTree.get pc (PTree.set n i s.st_code) = none := by
  by_cases hpc : pc = n
  · subst pc
    exact Or.inl hlt
  · rw [PTree.gso _ _ _ _ hpc]
    exact s.st_wf pc

private theorem update_instr_incr (s : state) (n : RTL.node)
    (i : RTL.Instruction) (hlt : Pos.lt n s.st_nextnode)
    (hempty : PTree.get n s.st_code = none) :
    state_incr s
      ⟨s.st_nextreg, s.st_nextnode, PTree.set n i s.st_code,
        update_instr_wf s n i hlt⟩ := by
  refine .intro _ _ (Pos.le_refl _) (Pos.le_refl _) ?_
  intro pc
  rw [PTree.gsspec]
  split <;> rename_i hpc
  · subst pc
    exact Or.inl hempty
  · exact Or.inr rfl

/-- Decidable empty-node check used by `update_instr`. -/
def check_empty_node (s : state) (n : RTL.node) :
    Decidable (PTree.get n s.st_code = none) := inferInstance

/-- `RTLgen.update_instr`. -/
def update_instr (n : RTL.node) (i : RTL.Instruction) : mon Unit := fun s =>
  if hlt : Pos.lt n s.st_nextnode then
    if hempty : PTree.get n s.st_code = none then
      .OK ()
        ⟨s.st_nextreg, s.st_nextnode, PTree.set n i s.st_code,
          update_instr_wf s n i hlt⟩
        (update_instr_incr s n i hlt hempty)
    else .Error [.MSG "RTLgen.update_instr"]
  else .Error [.MSG "RTLgen.update_instr"]

private theorem new_reg_incr (s : state) :
    state_incr s ⟨s.st_nextreg.succ, s.st_nextnode, s.st_code, s.st_wf⟩ :=
  .intro _ _ (Pos.le_refl _) (Pos.le_succ _) (fun _ => Or.inr rfl)

/-- `RTLgen.new_reg`. -/
def new_reg : mon reg := fun s =>
  .OK s.st_nextreg
    ⟨s.st_nextreg.succ, s.st_nextnode, s.st_code, s.st_wf⟩
    (new_reg_incr s)

/-! ## Translation mappings -/

/-- `RTLgen.init_mapping`. -/
def init_mapping : mapping := ⟨PTree.empty reg, []⟩

/-- `RTLgen.add_var`. -/
def add_var (map : mapping) (name : Ident) : mon (reg × mapping) :=
  bind new_reg fun r =>
    ret (r, ⟨PTree.set name r map.map_vars, map.map_letvars⟩)

/-- `RTLgen.add_vars`. -/
def add_vars (map : mapping) : List Ident → mon (List reg × mapping)
  | [] => ret ([], map)
  | name :: names =>
      bind2 (add_vars map names) fun regs map₁ =>
        bind (add_var map₁ name) fun result =>
          ret (result.1 :: regs, result.2)

/-- `RTLgen.find_var`. -/
def find_var (map : mapping) (name : Ident) : mon reg :=
  match PTree.get name map.map_vars with
  | none => error [.MSG "RTLgen: unbound variable ", .CTX name]
  | some r => ret r

/-- `RTLgen.add_letvar`. -/
def add_letvar (map : mapping) (r : reg) : mapping :=
  ⟨map.map_vars, r :: map.map_letvars⟩

/-- `RTLgen.find_letvar`. -/
def find_letvar (map : mapping) (idx : Nat) : mon reg :=
  match map.map_letvars[idx]? with
  | none => error [.MSG "RTLgen: unbound let variable"]
  | some r => ret r

/-! ## Optimized temporary generation -/

/-- `RTLgen.alloc_reg`. -/
def alloc_reg (map : mapping) : Expr → mon reg
  | .Evar id => find_var map id
  | .Eletvar n => find_letvar map n
  | _ => new_reg

/-- `RTLgen.alloc_regs`. -/
def alloc_regs (map : mapping) : ExprList → mon (List reg)
  | .Enil => ret []
  | .Econs a rest =>
      bind (alloc_reg map a) fun r =>
        bind (alloc_regs map rest) fun rs =>
          ret (r :: rs)

/-- `RTLgen.alloc_optreg`. -/
def alloc_optreg (map : mapping) : Option Ident → mon reg
  | some id => find_var map id
  | none => new_reg

/-! ## RTL generation helpers -/

/-- `RTLgen.add_move`. -/
def add_move (src dst : reg) (next : RTL.node) : mon RTL.node :=
  if src = dst then ret next
  else add_instr (.Iop .Omove [src] dst next)

/-- `RTLgen.exprlist_of_expr_list`. -/
def exprlist_of_expr_list (l : List Expr) : ExprList :=
  l.foldr .Econs .Enil

/-- `RTLgen.convert_builtin_arg`. -/
def convert_builtin_arg (a : BuiltinArg Expr) (rl : List A) :
    BuiltinArg A × List A :=
  match a with
  | .BA _ =>
      match rl with
      | r :: rs => (.BA r, rs)
      | [] => (.BA_int I32.zero, [])
  | .BA_int n => (.BA_int n, rl)
  | .BA_long n => (.BA_long n, rl)
  | .BA_float n => (.BA_float n, rl)
  | .BA_single n => (.BA_single n, rl)
  | .BA_loadstack chunk ofs => (.BA_loadstack chunk ofs, rl)
  | .BA_addrstack ofs => (.BA_addrstack ofs, rl)
  | .BA_loadglobal chunk id ofs => (.BA_loadglobal chunk id ofs, rl)
  | .BA_addrglobal id ofs => (.BA_addrglobal id ofs, rl)
  | .BA_splitlong hi lo =>
      let (hi', rl₁) := convert_builtin_arg hi rl
      let (lo', rl₂) := convert_builtin_arg lo rl₁
      (.BA_splitlong hi' lo', rl₂)
  | .BA_addptr a₁ a₂ =>
      let (a₁', rl₁) := convert_builtin_arg a₁ rl
      let (a₂', rl₂) := convert_builtin_arg a₂ rl₁
      (.BA_addptr a₁' a₂', rl₂)

/-- `RTLgen.convert_builtin_args`. -/
def convert_builtin_args : List (BuiltinArg Expr) → List A → List (BuiltinArg A)
  | [], _ => []
  | a :: args, rl =>
      let (a', rl') := convert_builtin_arg a rl
      a' :: convert_builtin_args args rl'

/-- `RTLgen.convert_builtin_res`. -/
def convert_builtin_res (map : mapping) (ty : Xtype) :
    BuiltinRes Ident → mon (BuiltinRes reg)
  | .BR id => bind (find_var map id) fun r => ret (.BR r)
  | .BR_none =>
      if ty = .Xvoid then ret .BR_none
      else bind new_reg fun r => ret (.BR r)
  | .BR_splitlong _ _ => error [.MSG "RTLgen: bad builtin_res"]

/-! ## Translation of expressions -/

mutual
  /-- `RTLgen.transl_expr`. -/
  def transl_expr (map : mapping) (a : Expr) (dst : reg)
      (next : RTL.node) : mon RTL.node :=
    match a with
    | .Evar id =>
        bind (find_var map id) fun r => add_move r dst next
    | .Eop op args =>
        bind (alloc_regs map args) fun regs =>
          bind (add_instr (.Iop op regs dst next)) fun first =>
            transl_exprlist map args regs first
    | .Eload chunk addr args =>
        bind (alloc_regs map args) fun regs =>
          bind (add_instr (.Iload chunk addr regs dst next)) fun first =>
            transl_exprlist map args regs first
    | .Econdition cond ifso ifnot =>
        bind (transl_expr map ifnot dst next) fun nfalse =>
          bind (transl_expr map ifso dst next) fun ntrue =>
            transl_condexpr map cond ntrue nfalse
    | .Elet bound body =>
        bind new_reg fun r =>
          bind (transl_expr (add_letvar map r) body dst next) fun nbody =>
            transl_expr map bound r nbody
    | .Eletvar n =>
        bind (find_letvar map n) fun r => add_move r dst next
    | .Ebuiltin ef args =>
        bind (alloc_regs map args) fun regs =>
          bind (add_instr (.Ibuiltin ef (regs.map .BA) (.BR dst) next)) fun first =>
            transl_exprlist map args regs first
    | .Eexternal id sg args =>
        bind (alloc_regs map args) fun regs =>
          bind (add_instr (.Icall sg (.inr id) regs dst next)) fun first =>
            transl_exprlist map args regs first

  /-- `RTLgen.transl_exprlist`. -/
  def transl_exprlist (map : mapping) (args : ExprList) (regs : List reg)
      (next : RTL.node) : mon RTL.node :=
    match args, regs with
    | .Enil, [] => ret next
    | .Econs arg rest, r :: rs =>
        bind (transl_exprlist map rest rs next) fun nrest =>
          transl_expr map arg r nrest
    | _, _ => error [.MSG "RTLgen.transl_exprlist"]

  /-- `RTLgen.transl_condexpr`. -/
  def transl_condexpr (map : mapping) (cond : CondExpr)
      (ntrue nfalse : RTL.node) : mon RTL.node :=
    match cond with
    | .CEcond c args =>
        bind (alloc_regs map args) fun regs =>
          bind (add_instr (.Icond c regs ntrue nfalse)) fun first =>
            transl_exprlist map args regs first
    | .CEcondition select ifso ifnot =>
        bind (transl_condexpr map ifnot ntrue nfalse) fun nelse =>
          bind (transl_condexpr map ifso ntrue nfalse) fun nthen =>
            transl_condexpr map select nthen nelse
    | .CElet bound body =>
        bind new_reg fun r =>
          bind (transl_condexpr (add_letvar map r) body ntrue nfalse) fun nbody =>
            transl_expr map bound r nbody
end

/-! ## Translation of exit expressions -/

/-- `RTLgen.transl_exit`. -/
def transl_exit (exits : List RTL.node) (n : Nat) : mon RTL.node :=
  match exits[n]? with
  | none => error [.MSG "RTLgen: wrong exit"]
  | some exit => ret exit

/-- `RTLgen.transl_jumptable`. -/
def transl_jumptable (exits : List RTL.node) : List Nat → mon (List RTL.node)
  | [] => ret []
  | target :: table =>
      bind (transl_exit exits target) fun node =>
        bind (transl_jumptable exits table) fun nodes =>
          ret (node :: nodes)

/-- `RTLgen.transl_exitexpr`. -/
def transl_exitexpr (map : mapping) (a : ExitExpr)
    (exits : List RTL.node) : mon RTL.node :=
  match a with
  | .XEexit n => transl_exit exits n
  | .XEjumptable arg table =>
      bind (alloc_reg map arg) fun r =>
        bind (transl_jumptable exits table) fun table' =>
          bind (add_instr (.Ijumptable r table')) fun first =>
            transl_expr map arg r first
  | .XEcondition cond ifso ifnot =>
      bind (transl_exitexpr map ifnot exits) fun nfalse =>
        bind (transl_exitexpr map ifso exits) fun ntrue =>
          transl_condexpr map cond ntrue nfalse
  | .XElet bound body =>
      bind new_reg fun r =>
        bind (transl_exitexpr (add_letvar map r) body exits) fun nbody =>
          transl_expr map bound r nbody

/-! ## Translation of statements -/

/-- Constructive interface for CompCert's extracted branch-layout heuristic
    `RTLgen.more_likely`.  Its answer only affects CFG layout, never program
    semantics. -/
class BranchPredictionOracle : Type where
  moreLikely : CondExpr → Stmt → Stmt → Bool

/-- `RTLgen.more_likely`. -/
def more_likely [oracle : BranchPredictionOracle]
    (cond : CondExpr) (ifso ifnot : Stmt) : Bool :=
  oracle.moreLikely cond ifso ifnot

/-- `RTLgen.labelmap`. -/
abbrev labelmap := PTree.t RTL.node

/-- `RTLgen.transl_stmt`. -/
def transl_stmt [BranchPredictionOracle] (map : mapping) (stmt : Stmt)
    (next : RTL.node) (exits : List RTL.node) (gotos : labelmap)
    (nret : RTL.node) (rret : Option reg) : mon RTL.node :=
  match stmt with
  | .Sskip => ret next
  | .Sassign id rhs =>
      bind (find_var map id) fun r => transl_expr map rhs r next
  | .Sstore chunk addr args rhs =>
      bind (alloc_regs map args) fun regs =>
        bind (alloc_reg map rhs) fun src =>
          bind (add_instr (.Istore chunk addr regs src next)) fun first =>
            bind (transl_expr map rhs src first) fun nsrc =>
              transl_exprlist map args regs nsrc
  | .Scall dest sig (.inl fn) args =>
      bind (alloc_reg map fn) fun rfn =>
        bind (alloc_regs map args) fun rargs =>
          bind (alloc_optreg map dest) fun dst =>
            bind (add_instr (.Icall sig (.inl rfn) rargs dst next)) fun ncall =>
              bind (transl_exprlist map args rargs ncall) fun nargs =>
                transl_expr map fn rfn nargs
  | .Scall dest sig (.inr id) args =>
      bind (alloc_regs map args) fun rargs =>
        bind (alloc_optreg map dest) fun dst =>
          bind (add_instr (.Icall sig (.inr id) rargs dst next)) fun ncall =>
            transl_exprlist map args rargs ncall
  | .Stailcall sig (.inl fn) args =>
      bind (alloc_reg map fn) fun rfn =>
        bind (alloc_regs map args) fun rargs =>
          bind (add_instr (.Itailcall sig (.inl rfn) rargs)) fun ncall =>
            bind (transl_exprlist map args rargs ncall) fun nargs =>
              transl_expr map fn rfn nargs
  | .Stailcall sig (.inr id) args =>
      bind (alloc_regs map args) fun rargs =>
        bind (add_instr (.Itailcall sig (.inr id) rargs)) fun ncall =>
          transl_exprlist map args rargs ncall
  | .Sbuiltin result ef args =>
      let exprs := exprlist_of_expr_list (params_of_builtin_args args)
      bind (alloc_regs map exprs) fun rargs =>
        let args' := convert_builtin_args args rargs
        bind (convert_builtin_res map (ef_sig ef).sig_res result) fun result' =>
          bind (add_instr (.Ibuiltin ef args' result' next)) fun nbuiltin =>
            transl_exprlist map exprs rargs nbuiltin
  | .Sseq first second =>
      bind (transl_stmt map second next exits gotos nret rret) fun nsecond =>
        transl_stmt map first nsecond exits gotos nret rret
  | .Sifthenelse cond ifso ifnot =>
      if more_likely cond ifso ifnot then
        bind (transl_stmt map ifnot next exits gotos nret rret) fun nfalse =>
          bind (transl_stmt map ifso next exits gotos nret rret) fun ntrue =>
            transl_condexpr map cond ntrue nfalse
      else
        bind (transl_stmt map ifso next exits gotos nret rret) fun ntrue =>
          bind (transl_stmt map ifnot next exits gotos nret rret) fun nfalse =>
            transl_condexpr map cond ntrue nfalse
  | .Sloop body =>
      bind reserve_instr fun loop =>
        bind (transl_stmt map body loop exits gotos nret rret) fun nbody =>
          bind (update_instr loop (.Inop nbody)) fun _ =>
            add_instr (.Inop nbody)
  | .Sblock body =>
      transl_stmt map body next (next :: exits) gotos nret rret
  | .Sexit n => transl_exit exits n
  | .Sswitch arg => transl_exitexpr map arg exits
  | .Sreturn result =>
      match result, rret with
      | none, _ => ret nret
      | some rhs, some r => transl_expr map rhs r nret
      | _, _ => error [.MSG "RTLgen: type mismatch on return"]
  | .Slabel label body =>
      bind (transl_stmt map body next exits gotos nret rret) fun nbody =>
        match PTree.get label gotos with
        | none => error [.MSG "RTLgen: unbound label"]
        | some node =>
            bind
              (handle_error (update_instr node (.Inop nbody))
                (error [.MSG "Multiply-defined label ", .CTX label]))
              fun _ => ret nbody
  | .Sgoto label =>
      match PTree.get label gotos with
      | none => error [.MSG "Undefined defined label ", .CTX label]
      | some node => ret node
termination_by stmt

/-- `RTLgen.alloc_label`. -/
def alloc_label (label : Label) (labels : labelmap) : mon labelmap :=
  bind reserve_instr fun node => ret (PTree.set label node labels)

/-- `RTLgen.reserve_labels`. -/
def reserve_labels (stmt : Stmt) (labels : labelmap) : mon labelmap :=
  match stmt with
  | .Sseq first second | .Sifthenelse _ first second =>
      bind (reserve_labels second labels) fun labels' =>
        reserve_labels first labels'
  | .Sloop body | .Sblock body => reserve_labels body labels
  | .Slabel label body =>
      bind (reserve_labels body labels) fun labels' =>
        alloc_label label labels'
  | _ => ret labels

/-! ## Functions and programs -/

/-- `RTLgen.ret_reg`. -/
def ret_reg (sig : Signature) (r : reg) : Option reg :=
  if sig.sig_res = .Xvoid then none else some r

/-- `RTLgen.transl_fun`. -/
def transl_fun [BranchPredictionOracle]
    (f : CminorSel.Function) : mon (RTL.node × List reg) :=
  bind (reserve_labels f.fn_body (PTree.empty RTL.node)) fun labels =>
    bind2 (add_vars init_mapping f.fn_params) fun rparams map₁ =>
      bind2 (add_vars map₁ f.fn_vars) fun _rvars map₂ =>
        bind new_reg fun rret =>
          let result := ret_reg f.fn_sig rret
          bind (add_instr (.Ireturn result)) fun nret =>
            bind (transl_stmt map₂ f.fn_body nret [] labels nret result) fun entry =>
              ret (entry, rparams)

/-- `RTLgen.transl_function`. -/
def transl_function [BranchPredictionOracle]
    (f : CminorSel.Function) : Res RTL.Function :=
  match transl_fun f init_state with
  | .Error msg => .error msg
  | .OK result s _ =>
      .ok
        { fn_sig := f.fn_sig
          fn_params := result.2
          fn_stacksize := f.fn_stackspace
          fn_code := s.st_code
          fn_entrypoint := result.1 }

/-- `RTLgen.transl_fundef`. -/
def transl_fundef [BranchPredictionOracle] :
    CminorSel.fundef → Res RTL.fundef :=
  transf_partial_fundef transl_function

/-- `RTLgen.transl_program`. -/
def transl_program [BranchPredictionOracle]
    (p : CminorSel.program) : Res RTL.program :=
  transform_partial_program transl_fundef p

end RTLgen
end LCC
