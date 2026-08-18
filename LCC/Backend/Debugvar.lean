/-
  LCC — Lean C Compiler
  Port of CompCert `backend/Debugvar.v`.

  This pass computes availability information for source-level variables and
  inserts debugging annotations at the starts and ends of their live ranges.
-/
import LCC.Backend.Linear
import LCC.Backend.Conventions
import LCC.Lib.Iteration
import LCC.Lib.Ordered

namespace LCC
namespace Debugvar

open Linear

/-! ## Safe debug expressions and normalization -/

/-- `Debugvar.safe_builtin_arg`. -/
def SafeBuiltinArg {A : Type} : BuiltinArg A → Prop
  | .BA _ | .BA_int _ | .BA_long _ | .BA_float _ | .BA_single _ => True
  | .BA_splitlong hi lo => SafeBuiltinArg hi ∧ SafeBuiltinArg lo
  | _ => False

/-- `Debugvar.debuginfo`. -/
abbrev debuginfo := {a : BuiltinArg loc // SafeBuiltinArg a}

/-- `Debugvar.normalize_debug_1`. -/
def normalize_debug_1 : BuiltinArg loc → Option debuginfo
  | .BA x => some ⟨.BA x, trivial⟩
  | .BA_int n => some ⟨.BA_int n, trivial⟩
  | .BA_long n => some ⟨.BA_long n, trivial⟩
  | .BA_float n => some ⟨.BA_float n, trivial⟩
  | .BA_single n => some ⟨.BA_single n, trivial⟩
  | .BA_splitlong (.BA hi) (.BA lo) =>
      some ⟨.BA_splitlong (.BA hi) (.BA lo), ⟨trivial, trivial⟩⟩
  | _ => none

/-- `Debugvar.normalize_debug`. -/
def normalize_debug : List (BuiltinArg loc) → Option debuginfo
  | [] => none
  | a :: rest =>
      match a with
      | .BA_int _ | .BA_long _ | .BA_float _ | .BA_single _ =>
          match normalize_debug rest with
          | some info => some info
          | none => normalize_debug_1 a
      | _ => normalize_debug_1 a

/-! ## Availability analysis -/

/-- `Debugvar.avail`.  Entries are kept in increasing identifier order. -/
abbrev avail := List (Ident × debuginfo)

/-- `Debugvar.set_state`. -/
def set_state (v : Ident) (i : debuginfo) : avail → avail
  | [] => [(v, i)]
  | (v', i') :: rest =>
      match OrderedType.compare v v' with
      | .eq => (v, i) :: rest
      | .lt => (v, i) :: (v', i') :: rest
      | .gt => (v', i') :: set_state v i rest

/-- `Debugvar.remove_state`. -/
def remove_state (v : Ident) : avail → avail
  | [] => []
  | (v', i') :: rest =>
      match OrderedType.compare v v' with
      | .eq => rest
      | .lt => (v', i') :: rest
      | .gt => (v', i') :: remove_state v rest

/-- `Debugvar.set_debug_info`. -/
def set_debug_info (v : Ident) (info : List (BuiltinArg loc))
    (s : avail) : avail :=
  match normalize_debug info with
  | some a => set_state v a s
  | none => remove_state v s

/-- `Debugvar.arg_no_overlap`. -/
def arg_no_overlap (l : loc) : BuiltinArg loc → Bool
  | .BA l' => decide (Loc.diff l' l)
  | .BA_splitlong hi lo => arg_no_overlap l hi && arg_no_overlap l lo
  | _ => true

/-- `Debugvar.kill`. -/
def kill (l : loc) (s : avail) : avail :=
  s.filter fun vi => arg_no_overlap l vi.2.1

/-- `Debugvar.kill_res`. -/
def kill_res : BuiltinRes mreg → avail → avail
  | .BR r, s => kill (.R r) s
  | .BR_none, s => s
  | .BR_splitlong hi lo, s => kill_res hi (kill_res lo s)

/-- `Debugvar.arg_preserved`. -/
def arg_preserved : BuiltinArg loc → Bool
  | .BA (.R r) => decide (r ∉ destroyed_at_call)
  | .BA (.S _ _ _) => true
  | .BA_splitlong hi lo => arg_preserved hi && arg_preserved lo
  | _ => true

/-- `Debugvar.kill_at_call`. -/
def kill_at_call (s : avail) : avail :=
  s.filter fun vi => arg_preserved vi.2.1

/-- `Debugvar.eq_arg`. -/
def eq_arg (a₁ a₂ : BuiltinArg loc) : Decidable (a₁ = a₂) := inferInstance

/-- `Debugvar.eq_debuginfo`. -/
def eq_debuginfo (i₁ i₂ : debuginfo) : Decidable (i₁ = i₂) := inferInstance

/-- `Debugvar.join`: intersection of two ordered availability states. -/
def join (s₁ s₂ : avail) : avail :=
  match s₁, s₂ with
  | [], _ => []
  | _, [] => []
  | (v₁, i₁) :: tail₁, (v₂, i₂) :: tail₂ =>
      match OrderedType.compare v₁ v₂ with
      | .eq =>
          if i₁ = i₂ then (v₁, i₁) :: join tail₁ tail₂
          else join tail₁ tail₂
      | .lt => join tail₁ ((v₂, i₂) :: tail₂)
      | .gt => join ((v₁, i₁) :: tail₁) tail₂
termination_by s₁.length + s₂.length
decreasing_by all_goals simp_wf <;> omega

/-- `Debugvar.eq_state`. -/
def eq_state (s₁ s₂ : avail) : Decidable (s₁ = s₂) := inferInstance

/-- `Debugvar.top`. -/
def top : avail := []

/-- `Debugvar.labelmap`. -/
abbrev labelmap := PTree.t avail × Bool

/-- `Debugvar.get_label`. -/
def get_label (lbl : label) (lm : labelmap) : Option avail :=
  PTree.get lbl lm.1

/-- `Debugvar.update_label`. -/
def update_label (lbl : label) (s₁ : avail) (lm : labelmap) :
    labelmap × avail :=
  match get_label lbl lm with
  | none => ((PTree.set lbl s₁ lm.1, true), s₁)
  | some s₂ =>
      let s := join s₁ s₂
      if s = s₂ then (lm, s₂) else ((PTree.set lbl s lm.1, true), s)

/-- `Debugvar.update_labels`. -/
def update_labels : List label → avail → labelmap → labelmap
  | [], _, lm => lm
  | lbl :: lbls, s, lm =>
      update_labels lbls s (update_label lbl s lm).1

/-- `Debugvar.is_debug_setvar`. -/
def is_debug_setvar : ExternalFunction → Option Ident
  | .EF_debug kind text _ =>
      if kind = Pos.ofNat 2 then some text else none
  | _ => none

/-- `Debugvar.is_builtin_debug_setvar`. -/
def is_builtin_debug_setvar : Instruction → Option Ident
  | .Lbuiltin ef _ .BR_none => is_debug_setvar ef
  | _ => none

/-- `Debugvar.transfer`. -/
def transfer (lm : labelmap) (before : Option avail) (i : Instruction) :
    labelmap × Option avail :=
  match before with
  | none =>
      match i with
      | .Llabel lbl => (lm, get_label lbl lm)
      | _ => (lm, none)
  | some s =>
      match i with
      | .Lgetstack _ _ _ rd => (lm, some (kill (.R rd) s))
      | .Lsetstack _ sl ofs ty => (lm, some (kill (.S sl ofs ty) s))
      | .Lop _ _ dst => (lm, some (kill (.R dst) s))
      | .Lload _ _ _ dst => (lm, some (kill (.R dst) s))
      | .Lstore _ _ _ _ => (lm, before)
      | .Lcall _ _ => (lm, some (kill_at_call s))
      | .Ltailcall _ _ => (lm, none)
      | .Lbuiltin ef args res =>
          let s' :=
            match is_debug_setvar ef with
            | some v => set_debug_info v args s
            | none => s
          (lm, some (kill_res res s'))
      | .Llabel lbl =>
          let (lm₁, s₁) := update_label lbl s lm
          (lm₁, some s₁)
      | .Lgoto lbl =>
          let (lm₁, _) := update_label lbl s lm
          (lm₁, none)
      | .Lcond _ _ lbl =>
          let (lm₁, _) := update_label lbl s lm
          (lm₁, before)
      | .Ljumptable _ lbls => (update_labels lbls s lm, none)
      | .Lreturn => (lm, none)

/-- `Debugvar.ana_code`. -/
def ana_code : labelmap → Option avail → code → labelmap
  | lm, _, [] => lm
  | lm, before, i :: c =>
      let (lm₁, after) := transfer lm before i
      ana_code lm₁ after c

/-- `Debugvar.ana_iter`. -/
def ana_iter (c : code) (lm : labelmap) : labelmap ⊕ labelmap :=
  let lm' := ana_code (lm.1, false) (some top) c
  if lm'.2 then .inr lm' else .inl lm

/-- `Debugvar.ana_function`. -/
def ana_function (f : Function) : Option labelmap :=
  PrimIter.iterate (ana_iter f.fn_code) (PTree.empty avail, false)

/-! ## Code transformation -/

/-- `Debugvar.diff`. -/
def diff (s₁ s₂ : avail) : avail :=
  match s₁, s₂ with
  | [], _ => []
  | all₁, [] => all₁
  | (v₁, i₁) :: tail₁, (v₂, i₂) :: tail₂ =>
      match OrderedType.compare v₁ v₂ with
      | .eq =>
          if i₁ = i₂ then diff tail₁ tail₂
          else (v₁, i₁) :: diff tail₁ tail₂
      | .lt => (v₁, i₁) :: diff tail₁ ((v₂, i₂) :: tail₂)
      | .gt => diff ((v₁, i₁) :: tail₁) tail₂
termination_by s₁.length + s₂.length
decreasing_by all_goals simp_wf <;> omega

/-- `Debugvar.delta_state`. -/
def delta_state (before after : Option avail) : avail × avail :=
  match before, after with
  | none, none => ([], [])
  | some b, none => (b, [])
  | none, some a => ([], a)
  | some b, some a => (diff b a, diff a b)

/-- `Debugvar.add_start_range`. -/
def add_start_range (vi : Ident × debuginfo) (c : code) : code :=
  .Lbuiltin (.EF_debug (Pos.ofNat 3) vi.1 []) [vi.2.1] .BR_none :: c

/-- `Debugvar.add_end_range`. -/
def add_end_range (vi : Ident × debuginfo) (c : code) : code :=
  .Lbuiltin (.EF_debug (Pos.ofNat 4) vi.1 []) [] .BR_none :: c

/-- `Debugvar.add_delta_ranges`. -/
def add_delta_ranges (before after : Option avail) (c : code) : code :=
  let (killed, born) := delta_state before after
  killed.foldr add_end_range (born.foldr add_start_range c)

/-- `Debugvar.skip_debug_setvar`. -/
def skip_debug_setvar (lm : labelmap) : Option avail → code → Option avail
  | before, [] => before
  | before, i :: c =>
      match is_builtin_debug_setvar i with
      | some _ => skip_debug_setvar lm (transfer lm before i).2 c
      | none => before

/-- `Debugvar.transf_code`. -/
def transf_code (lm : labelmap) : Option avail → code → code
  | _, [] => []
  | before, .Lgoto lbl₁ :: .Llabel lbl₂ :: c =>
      let after := get_label lbl₂ lm
      .Lgoto lbl₁ :: .Llabel lbl₂ ::
        add_delta_ranges before after (transf_code lm after c)
  | before, i :: c =>
      let after := skip_debug_setvar lm (transfer lm before i).2 c
      i :: add_delta_ranges before after (transf_code lm after c)

/-- `Debugvar.transf_function`. -/
def transf_function (f : Function) : Res Function :=
  match ana_function f with
  | none => .error (msg "Debugvar: analysis diverges")
  | some lm => .ok ⟨f.fn_sig, f.fn_stacksize,
      transf_code lm (some top) f.fn_code⟩

/-- `Debugvar.transf_fundef`. -/
def transf_fundef (fd : fundef) : Res fundef :=
  transf_partial_fundef transf_function fd

/-- `Debugvar.transf_program`. -/
def transf_program (p : program) : Res program :=
  transform_partial_program transf_fundef p

end Debugvar
end LCC
