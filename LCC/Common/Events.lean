/-
  LCC — Lean C Compiler
  Port of CompCert `common/Events.v`.

  This slice introduces observable event values, finite traces, and the
  relation connecting event values to semantic values.  Infinite traces and
  external-call semantics follow in subsequent slices.
-/
import LCC.Common.Globalenvs
import LCC.Common.Builtins

namespace LCC

/-! ## Events and finite traces -/

/-- `Events.eventval`: observable values never expose raw memory blocks. -/
inductive Eventval : Type where
  | EVint (i : Int32)
  | EVlong (i : Int64)
  | EVfloat (f : Float)
  | EVsingle (f : Float32')
  | EVptr_global (id : Ident) (ofs : Ptrofs)
  deriving DecidableEq, Repr

/-- `Events.event`. -/
inductive Event : Type where
  | Event_syscall (name : String) (args : List Eventval) (result : Eventval)
  | Event_vload (chunk : MemoryChunk) (id : Ident) (ofs : Ptrofs) (result : Eventval)
  | Event_vstore (chunk : MemoryChunk) (id : Ident) (ofs : Ptrofs) (value : Eventval)
  | Event_annot (text : String) (args : List Eventval)
  deriving DecidableEq, Repr

/-- `Events.trace`. -/
abbrev Trace := List Event

/-- `Events.E0`. -/
def E0 : Trace := []

/-- `Events.Eapp`. -/
def Eapp (t₁ t₂ : Trace) : Trace := t₁ ++ t₂

infixr:60 " ** " => Eapp

/-- `Events.traceinf`: an infinite trace.  Lean represents the coinductive
    stream extensionally as its observation at every natural index. -/
abbrev TraceInf := Nat → Event

/-- `Events.Econsinf`: prepend one event to an infinite trace. -/
def Econsinf (ev : Event) (T : TraceInf) : TraceInf
  | 0 => ev
  | n + 1 => T n

/-- `Events.Eappinf`: prepend a finite trace to an infinite trace. -/
def Eappinf : Trace → TraceInf → TraceInf
  | [], T => T
  | ev :: t, T => Econsinf ev (Eappinf t T)

infixr:60 " *** " => Eappinf

/-- `Events.E0_left`. -/
@[simp] theorem E0_left (t : Trace) : E0 ** t = t := rfl

/-- `Events.E0_right`. -/
@[simp] theorem E0_right (t : Trace) : t ** E0 = t := by simp [E0, Eapp]

/-- `Events.Eapp_assoc`. -/
theorem Eapp_assoc (t₁ t₂ t₃ : Trace) :
    (t₁ ** t₂) ** t₃ = t₁ ** (t₂ ** t₃) := by
  simp [Eapp, List.append_assoc]

/-- `Events.Eapp_E0_inv`. -/
theorem Eapp_E0_inv {t₁ t₂ : Trace} (h : t₁ ** t₂ = E0) :
    t₁ = E0 ∧ t₂ = E0 := by
  cases t₁ with
  | nil => simpa [Eapp, E0] using h
  | cons e t => simp [Eapp, E0] at h

/-- `Events.E0_left_inf`. -/
@[simp] theorem E0_left_inf (T : TraceInf) : E0 *** T = T := rfl

/-- `Events.Eappinf_assoc`. -/
theorem Eappinf_assoc (t₁ t₂ : Trace) (T : TraceInf) :
    (t₁ ** t₂) *** T = t₁ *** (t₂ *** T) := by
  induction t₁ with
  | nil => rfl
  | cons ev t ih =>
    simp only [Eapp, List.cons_append, Eappinf]
    exact congrArg (Econsinf ev) (by simpa [Eapp] using ih)

/-! ### Bisimilarity of infinite traces -/

/-- `Events.traceinf_sim`: extensional stream equality is the Lean
    realization of CompCert's event-by-event bisimilarity. -/
def TraceInfSim (T₁ T₂ : TraceInf) : Prop := T₁ = T₂

/-- `Events.traceinf_sim_cons`. -/
theorem traceinf_sim_cons (ev : Event) {T₁ T₂ : TraceInf}
    (h : TraceInfSim T₁ T₂) :
    TraceInfSim (Econsinf ev T₁) (Econsinf ev T₂) := by
  exact congrArg (Econsinf ev) h

/-- `Events.traceinf_sim_refl`. -/
theorem traceinf_sim_refl (T : TraceInf) : TraceInfSim T T := rfl

/-- `Events.traceinf_sim_sym`. -/
theorem traceinf_sim_sym {T₁ T₂ : TraceInf} (h : TraceInfSim T₁ T₂) :
    TraceInfSim T₂ T₁ := h.symm

/-- `Events.traceinf_sim_trans`. -/
theorem traceinf_sim_trans {T₁ T₂ T₃ : TraceInf}
    (h₁₂ : TraceInfSim T₁ T₂) (h₂₃ : TraceInfSim T₂ T₃) :
    TraceInfSim T₁ T₃ := h₁₂.trans h₂₃

/-- `Events.traceinf_sim'`: chunkwise bisimilarity.  With extensional streams,
    this coincides with `TraceInfSim`. -/
def TraceInfSim' (T₁ T₂ : TraceInf) : Prop := T₁ = T₂

/-- `Events.traceinf_sim'_cons`. -/
theorem traceinf_sim'_cons (t : Trace) {T₁ T₂ : TraceInf}
    (_hne : t ≠ E0) (h : TraceInfSim' T₁ T₂) :
    TraceInfSim' (t *** T₁) (t *** T₂) := by
  exact congrArg (Eappinf t) h

/-- `Events.traceinf_sim'_sim`. -/
theorem traceinf_sim'_sim {T₁ T₂ : TraceInf} (h : TraceInfSim' T₁ T₂) :
    TraceInfSim T₁ T₂ := h

/-! ### Alternate infinite concatenations -/

/-- `Events.traceinf'`: the alternate presentation by nonempty finite chunks.
    Its observable content is an infinite trace; `Econsinf'` records each
    nonempty chunk by prepending it. -/
abbrev TraceInf' := TraceInf

/-- `Events.Econsinf'`. -/
def Econsinf' (t : Trace) (T : TraceInf') (_hne : t ≠ E0) : TraceInf' :=
  t *** T

/-- `Events.split_traceinf'`: expose the first event of a nonempty finite
    chunk, retaining any nonempty tail as the next chunk. -/
def split_traceinf' (t : Trace) (T : TraceInf') (hne : t ≠ E0) :
    Event × TraceInf' :=
  match t with
  | [] => False.elim (hne rfl)
  | ev :: tail =>
      if htail : tail = E0 then (ev, T)
      else (ev, Econsinf' tail T htail)

/-- `Events.traceinf_of_traceinf'`. -/
def traceinf_of_traceinf' (T : TraceInf') : TraceInf := T

/-- `Events.unroll_traceinf'`: every alternate infinite trace exposes a
    singleton first chunk. -/
theorem unroll_traceinf' (T : TraceInf') :
    T = Econsinf' [T 0] (fun n => T (n + 1)) (by simp [E0]) := by
  funext n
  cases n <;> rfl

/-- `Events.unroll_traceinf`. -/
theorem unroll_traceinf (T : TraceInf) :
    T = Econsinf (T 0) (fun n => T (n + 1)) := by
  funext n
  cases n <;> rfl

/-- `Events.traceinf_traceinf'_app`. -/
theorem traceinf_traceinf'_app (t : Trace) (T : TraceInf') (hne : t ≠ E0) :
    traceinf_of_traceinf' (Econsinf' t T hne) =
      t *** traceinf_of_traceinf' T := rfl

/-- `Events.trace_prefix`. -/
def trace_prefix (t₁ t₂ : Trace) : Prop := ∃ t₃, t₂ = t₁ ** t₃

/-- `Events.trace_prefix_app`. -/
theorem trace_prefix_app {t₁ t₂ : Trace} (t : Trace)
    (h : trace_prefix t₁ t₂) : trace_prefix (t ** t₁) (t ** t₂) := by
  rcases h with ⟨t₃, rfl⟩
  exact ⟨t₃, (Eapp_assoc t t₁ t₃).symm⟩

/-- `Events.traceinf_prefix`. -/
def traceinf_prefix (t : Trace) (T : TraceInf) : Prop :=
  ∃ T', T = t *** T'

/-- `Events.traceinf_prefix_app`. -/
theorem traceinf_prefix_app {t₁ : Trace} {T₂ : TraceInf} (t : Trace)
    (h : traceinf_prefix t₁ T₂) :
    traceinf_prefix (t ** t₁) (t *** T₂) := by
  rcases h with ⟨T₃, rfl⟩
  exact ⟨T₃, (Eappinf_assoc t t₁ T₃).symm⟩

/-! ## Relating semantic values and event values -/

/-- `Events.eventval_match`. -/
inductive EventvalMatch (ge : Senv.T) : Eventval → Typ → Val → Prop where
  | ev_match_int (i : Int32) : EventvalMatch ge (.EVint i) .Tint (.Vint i)
  | ev_match_long (i : Int64) : EventvalMatch ge (.EVlong i) .Tlong (.Vlong i)
  | ev_match_float (f : Float) : EventvalMatch ge (.EVfloat f) .Tfloat (.Vfloat f)
  | ev_match_single (f : Float32') : EventvalMatch ge (.EVsingle f) .Tsingle (.Vsingle f)
  | ev_match_ptr (id : Ident) (b : Block) (ofs : Ptrofs)
      (hpub : ge.public_symbol id = true)
      (hfind : ge.find_symbol id = some b) :
      EventvalMatch ge (.EVptr_global id ofs) Tptr (.Vptr b ofs)

/-- `Events.eventval_list_match`. -/
inductive EventvalListMatch (ge : Senv.T) :
    List Eventval → List Typ → List Val → Prop where
  | evl_match_nil : EventvalListMatch ge [] [] []
  | evl_match_cons {ev evl ty tyl v vl} :
      EventvalMatch ge ev ty v → EventvalListMatch ge evl tyl vl →
      EventvalListMatch ge (ev :: evl) (ty :: tyl) (v :: vl)

/-- `Events.eventval_match_type`. -/
theorem eventval_match_type {ge : Senv.T} {ev : Eventval} {ty : Typ} {v : Val}
    (h : EventvalMatch ge ev ty v) : Val.has_type v ty := by
  cases h <;> simp [Val.has_type, Tptr, Archi.ptr64]

/-- `Events.eventval_list_match_length`. -/
theorem eventval_list_match_length {ge : Senv.T} {evl : List Eventval}
    {tyl : List Typ} {vl : List Val} (h : EventvalListMatch ge evl tyl vl) :
    vl.length = tyl.length := by
  induction h <;> simp_all

/-- `Events.eventval_match_lessdef`. -/
theorem eventval_match_lessdef {ge : Senv.T} {ev : Eventval} {ty : Typ} {v₁ v₂ : Val}
    (hm : EventvalMatch ge ev ty v₁) (hld : Val.lessdef v₁ v₂) :
    EventvalMatch ge ev ty v₂ := by
  cases hm <;> cases hld <;> constructor <;> assumption

/-- `Events.eventval_list_match_lessdef`. -/
theorem eventval_list_match_lessdef {ge : Senv.T} {evl : List Eventval}
    {tyl : List Typ} {vl₁ vl₂ : List Val}
    (hm : EventvalListMatch ge evl tyl vl₁) (hld : Val.lessdef_list vl₁ vl₂) :
    EventvalListMatch ge evl tyl vl₂ := by
  induction hm generalizing vl₂ with
  | evl_match_nil => cases hld; exact .evl_match_nil
  | evl_match_cons hhead htail ih =>
    cases hld with
    | lessdef_list_cons hd hds =>
      exact .evl_match_cons (eventval_match_lessdef hhead hd) (ih hds)

/-- `Events.eventval_match_determ_1`. -/
theorem eventval_match_determ_1 {ge : Senv.T} {ev : Eventval} {ty : Typ} {v₁ v₂ : Val}
    (h₁ : EventvalMatch ge ev ty v₁) (h₂ : EventvalMatch ge ev ty v₂) : v₁ = v₂ := by
  cases h₁ <;> cases h₂ <;> simp_all

/-- `Events.eventval_match_determ_2`. -/
theorem eventval_match_determ_2 {ge : Senv.T} {ev₁ ev₂ : Eventval} {ty : Typ} {v : Val}
    (h₁ : EventvalMatch ge ev₁ ty v) (h₂ : EventvalMatch ge ev₂ ty v) : ev₁ = ev₂ := by
  cases h₁ <;> cases h₂ <;> simp_all
  next id₁ b ofs hp₁ hf₁ id₂ hp₂ hf₂ =>
    have hid : id₁ = id₂ := ge.find_symbol_injective hf₁ hf₂
    subst id₂
    rfl

/-- `Events.eventval_list_match_determ_2`. -/
theorem eventval_list_match_determ_2 {ge : Senv.T} {evl₁ evl₂ : List Eventval}
    {tyl : List Typ} {vl : List Val} (h₁ : EventvalListMatch ge evl₁ tyl vl)
    (h₂ : EventvalListMatch ge evl₂ tyl vl) : evl₁ = evl₂ := by
  induction h₁ generalizing evl₂ with
  | evl_match_nil => cases h₂; rfl
  | evl_match_cons hhead htail ih =>
    cases h₂ with
    | evl_match_cons hhead₂ htail₂ =>
      rw [eventval_match_determ_2 hhead hhead₂, ih htail₂]

/-- `Events.eventval_valid`. -/
def eventval_valid (ge : Senv.T) : Eventval → Prop
  | .EVptr_global id _ => ge.public_symbol id = true
  | _ => True

/-- `Events.eventval_type`. -/
def eventval_type : Eventval → Typ
  | .EVint _ => .Tint
  | .EVlong _ => .Tlong
  | .EVfloat _ => .Tfloat
  | .EVsingle _ => .Tsingle
  | .EVptr_global _ _ => Tptr

/-- `Events.eventval_match_valid`. -/
theorem eventval_match_valid {ge : Senv.T} {ev : Eventval} {ty : Typ} {v : Val}
    (h : EventvalMatch ge ev ty v) : eventval_valid ge ev := by
  cases h <;> simp_all [eventval_valid]

/-- `Events.eventval_match_receptive`: replacing an observable result by a
    valid result of the same event type yields a corresponding semantic
    value. -/
theorem eventval_match_receptive {ge : Senv.T} {ev₁ ev₂ : Eventval}
    {ty : Typ} {v₁ : Val} (hm : EventvalMatch ge ev₁ ty v₁)
    (hv₁ : eventval_valid ge ev₁) (hv₂ : eventval_valid ge ev₂)
    (hty : eventval_type ev₁ = eventval_type ev₂) :
    ∃ v₂, EventvalMatch ge ev₂ ty v₂ := by
  cases hm <;> cases ev₂ <;>
    simp_all [eventval_valid, eventval_type, Tptr, Archi.ptr64]
  all_goals first
    | exact ⟨_, .ev_match_int _⟩
    | exact ⟨_, .ev_match_long _⟩
    | exact ⟨_, .ev_match_float _⟩
    | exact ⟨_, .ev_match_single _⟩
    | (obtain ⟨b, hb⟩ := ge.public_symbol_exists hv₂
       exact ⟨.Vptr b _, .ev_match_ptr _ b _ hv₂ hb⟩)

/-- `Events.eventval_match_same_type`. -/
theorem eventval_match_same_type {ge : Senv.T} {ev₁ ev₂ : Eventval} {ty : Typ}
    {v₁ v₂ : Val} (h₁ : EventvalMatch ge ev₁ ty v₁)
    (h₂ : EventvalMatch ge ev₂ ty v₂) : eventval_type ev₁ = eventval_type ev₂ := by
  cases h₁ <;> cases h₂ <;> rfl

/-! ## Invariance under symbol-environment changes -/

/-- `Events.eventval_valid_preserved`. -/
theorem eventval_valid_preserved {ge₁ ge₂ : Senv.T}
    (hpub : ∀ id, ge₂.public_symbol id = ge₁.public_symbol id)
    {ev : Eventval} (h : eventval_valid ge₁ ev) : eventval_valid ge₂ ev := by
  cases ev <;> simp_all [eventval_valid]

/-- `Events.eventval_match_preserved`. -/
theorem eventval_match_preserved {ge₁ ge₂ : Senv.T}
    (hpub : ∀ id, ge₂.public_symbol id = ge₁.public_symbol id)
    (hfind : ∀ id, ge₂.find_symbol id = ge₁.find_symbol id)
    {ev : Eventval} {ty : Typ} {v : Val} (h : EventvalMatch ge₁ ev ty v) :
    EventvalMatch ge₂ ev ty v := by
  cases h with
  | ev_match_int => exact .ev_match_int _
  | ev_match_long => exact .ev_match_long _
  | ev_match_float => exact .ev_match_float _
  | ev_match_single => exact .ev_match_single _
  | ev_match_ptr id b ofs hp hf =>
    exact .ev_match_ptr id b ofs (by rw [hpub]; exact hp) (by rw [hfind]; exact hf)

/-- `Events.eventval_list_match_preserved`. -/
theorem eventval_list_match_preserved {ge₁ ge₂ : Senv.T}
    (hpub : ∀ id, ge₂.public_symbol id = ge₁.public_symbol id)
    (hfind : ∀ id, ge₂.find_symbol id = ge₁.find_symbol id)
    {evl : List Eventval} {tyl : List Typ} {vl : List Val}
    (h : EventvalListMatch ge₁ evl tyl vl) : EventvalListMatch ge₂ evl tyl vl := by
  induction h with
  | evl_match_nil => exact .evl_match_nil
  | evl_match_cons hhead _ ih =>
    exact .evl_match_cons (eventval_match_preserved hpub hfind hhead) ih

/-! ## Compatibility with memory injections -/

/-- `Events.symbols_inject`: compatibility of two symbol environments with a
    memory injection.  Public symbols must be preserved, mapped symbols have
    zero displacement, every public source symbol is mapped, and volatility
    is preserved along mapped blocks. -/
def symbols_inject (f : Meminj) (ge₁ ge₂ : Senv.T) : Prop :=
  (∀ id, ge₂.public_symbol id = ge₁.public_symbol id) ∧
  (∀ id b₁ b₂ delta, f b₁ = some (b₂, delta) →
    ge₁.find_symbol id = some b₁ →
    delta = 0 ∧ ge₂.find_symbol id = some b₂) ∧
  (∀ id b₁, ge₁.public_symbol id = true →
    ge₁.find_symbol id = some b₁ →
    ∃ b₂, f b₁ = some (b₂, 0) ∧ ge₂.find_symbol id = some b₂) ∧
  (∀ b₁ b₂ delta, f b₁ = some (b₂, delta) →
    ge₂.block_is_volatile b₂ = ge₁.block_is_volatile b₁)

/-- `Events.eventval_match_inject`: transport an event-value match along a
    compatible value and symbol injection. -/
theorem eventval_match_inject {f : Meminj} {ge₁ ge₂ : Senv.T}
    (hs : symbols_inject f ge₁ ge₂) {ev : Eventval} {ty : Typ} {v₁ v₂ : Val}
    (hm : EventvalMatch ge₁ ev ty v₁) (hi : Val.inject f v₁ v₂) :
    EventvalMatch ge₂ ev ty v₂ := by
  rcases hs with ⟨hpub, _hmap, hpublic, _hvol⟩
  cases hm with
  | ev_match_int i => cases hi; exact .ev_match_int i
  | ev_match_long i => cases hi; exact .ev_match_long i
  | ev_match_float x => cases hi; exact .ev_match_float x
  | ev_match_single x => cases hi; exact .ev_match_single x
  | ev_match_ptr id b ofs hp hf =>
    cases hi with
    | inject_ptr _ _ b₂ ofs₂ delta hfb heq =>
      obtain ⟨b₃, hb₃, hf₃⟩ := hpublic id b hp hf
      have heqmap : (b₂, delta) = (b₃, 0) := by
        exact Option.some.inj (hfb.symm.trans hb₃)
      cases heqmap
      have hofs : ofs₂ = ofs := by
        change ofs₂ = POfs.add ofs POfs.zero at heq
        simpa [POfs.add_zero] using heq
      subst ofs₂
      change EventvalMatch ge₂ (.EVptr_global id ofs) Tptr
        (.Vptr b₂ (POfs.add ofs POfs.zero))
      rw [POfs.add_zero]
      exact .ev_match_ptr id b₂ ofs (by rw [hpub]; exact hp) hf₃

/-- `Events.eventval_match_inject_2`: every matched source event value has a
    compatible matched target semantic value. -/
theorem eventval_match_inject_2 {f : Meminj} {ge₁ ge₂ : Senv.T}
    (hs : symbols_inject f ge₁ ge₂) {ev : Eventval} {ty : Typ} {v₁ : Val}
    (hm : EventvalMatch ge₁ ev ty v₁) :
    ∃ v₂, EventvalMatch ge₂ ev ty v₂ ∧ Val.inject f v₁ v₂ := by
  rcases hs with ⟨hpub, hmap, hpublic, hvol⟩
  cases hm with
  | ev_match_int i => exact ⟨.Vint i, .ev_match_int i, .inject_int i⟩
  | ev_match_long i => exact ⟨.Vlong i, .ev_match_long i, .inject_long i⟩
  | ev_match_float x => exact ⟨.Vfloat x, .ev_match_float x, .inject_float x⟩
  | ev_match_single x => exact ⟨.Vsingle x, .ev_match_single x, .inject_single x⟩
  | ev_match_ptr id b ofs hp hf =>
    obtain ⟨b₂, hb₂, hf₂⟩ := hpublic id b hp hf
    exact ⟨.Vptr b₂ ofs, .ev_match_ptr id b₂ ofs (by rw [hpub]; exact hp) hf₂,
      .inject_ptr b ofs b₂ ofs 0 hb₂ (by
        change ofs = POfs.add ofs POfs.zero
        exact (POfs.add_zero ofs).symm)⟩

/-- `Events.eventval_list_match_inject`. -/
theorem eventval_list_match_inject {f : Meminj} {ge₁ ge₂ : Senv.T}
    (hs : symbols_inject f ge₁ ge₂) {evl : List Eventval} {tyl : List Typ}
    {vl₁ vl₂ : List Val} (hm : EventvalListMatch ge₁ evl tyl vl₁)
    (hi : Val.inject_list f vl₁ vl₂) : EventvalListMatch ge₂ evl tyl vl₂ := by
  induction hm generalizing vl₂ with
  | evl_match_nil => cases hi; exact .evl_match_nil
  | evl_match_cons hh ht ih =>
    cases hi with
    | inject_list_cons hi₁ hil =>
      exact .evl_match_cons (eventval_match_inject hs hh hi₁) (ih hil)

/-! ## Matching traces across symbol environments -/

/-- `Events.match_traces`: matching traces for one transition.  Program
    supplied arguments agree; results supplied by the outside world may vary
    while retaining validity and type. -/
inductive MatchTraces (ge : Senv.T) : Trace → Trace → Prop where
  | match_traces_E0 : MatchTraces ge [] []
  | match_traces_syscall (name : String) (args : List Eventval) (res₁ res₂ : Eventval)
      (hv₁ : eventval_valid ge res₁) (hv₂ : eventval_valid ge res₂)
      (hty : eventval_type res₁ = eventval_type res₂) :
      MatchTraces ge [.Event_syscall name args res₁] [.Event_syscall name args res₂]
  | match_traces_vload (chunk : MemoryChunk) (id : Ident) (ofs : Ptrofs)
      (res₁ res₂ : Eventval) (hv₁ : eventval_valid ge res₁)
      (hv₂ : eventval_valid ge res₂)
      (hty : eventval_type res₁ = eventval_type res₂) :
      MatchTraces ge [.Event_vload chunk id ofs res₁] [.Event_vload chunk id ofs res₂]
  | match_traces_vstore (chunk : MemoryChunk) (id : Ident) (ofs : Ptrofs)
      (arg : Eventval) :
      MatchTraces ge [.Event_vstore chunk id ofs arg] [.Event_vstore chunk id ofs arg]
  | match_traces_annot (text : String) (args : List Eventval) :
      MatchTraces ge [.Event_annot text args] [.Event_annot text args]

/-- `Events.match_traces_preserved`. -/
theorem match_traces_preserved {ge₁ ge₂ : Senv.T}
    (hpub : ∀ id, ge₂.public_symbol id = ge₁.public_symbol id)
    {t₁ t₂ : Trace} (h : MatchTraces ge₁ t₁ t₂) : MatchTraces ge₂ t₁ t₂ := by
  cases h with
  | match_traces_E0 => exact .match_traces_E0
  | match_traces_syscall name args r₁ r₂ h₁ h₂ hty =>
    exact .match_traces_syscall name args r₁ r₂
      (eventval_valid_preserved hpub h₁) (eventval_valid_preserved hpub h₂) hty
  | match_traces_vload chunk id ofs r₁ r₂ h₁ h₂ hty =>
    exact .match_traces_vload chunk id ofs r₁ r₂
      (eventval_valid_preserved hpub h₁) (eventval_valid_preserved hpub h₂) hty
  | match_traces_vstore => exact .match_traces_vstore _ _ _ _
  | match_traces_annot => exact .match_traces_annot _ _

/-- Symbol injection preserves trace matching (only public-symbol validity is
    relevant to `MatchTraces`). -/
theorem match_traces_inject {f : Meminj} {ge₁ ge₂ : Senv.T}
    (hs : symbols_inject f ge₁ ge₂) {t₁ t₂ : Trace}
    (hm : MatchTraces ge₁ t₁ t₂) : MatchTraces ge₂ t₁ t₂ :=
  match_traces_preserved hs.1 hm

/-! ## Output traces -/

/-- `Events.output_event`: an event that takes no result from the outside
    world. -/
def output_event : Event → Prop
  | .Event_syscall _ _ _ => False
  | .Event_vload _ _ _ _ => False
  | .Event_vstore _ _ _ _ => True
  | .Event_annot _ _ => True

/-- `Events.output_trace`: every event in the trace is an output event. -/
def output_trace : Trace → Prop
  | [] => True
  | ev :: t => output_event ev ∧ output_trace t

@[simp] theorem output_trace_E0 : output_trace E0 := trivial

/-- Output traces are closed under concatenation. -/
theorem output_trace_app {t₁ t₂ : Trace} :
    output_trace (t₁ ** t₂) ↔ output_trace t₁ ∧ output_trace t₂ := by
  induction t₁ with
  | nil => simp [Eapp, output_trace]
  | cons ev t ih =>
    simp only [Eapp, List.cons_append, output_trace]
    constructor
    · rintro ⟨hev, htail⟩
      exact ⟨⟨hev, (ih.mp htail).1⟩, (ih.mp htail).2⟩
    · rintro ⟨⟨hev, ht⟩, ht₂⟩
      exact ⟨hev, ih.mpr ⟨ht, ht₂⟩⟩

/-- A matched output trace cannot vary: only system calls and volatile loads
    allow distinct matching results, and neither is an output event. -/
theorem match_traces_output_determ {ge : Senv.T} {t₁ t₂ : Trace}
    (hm : MatchTraces ge t₁ t₂) (hout : output_trace t₁) : t₁ = t₂ := by
  cases hm <;> simp_all [output_trace, output_event]

/-! ## Semantics of volatile memory accesses -/

/-- `Events.volatile_load`. -/
inductive VolatileLoad (ge : Senv.T) :
    MemoryChunk → Mem → Block → Ptrofs → Trace → Val → Prop where
  | volatile_load_vol (chunk m b ofs id ev v)
      (hvol : ge.block_is_volatile b = true)
      (hfind : ge.find_symbol id = some b)
      (hmatch : EventvalMatch ge ev (type_of_chunk chunk) v) :
      VolatileLoad ge chunk m b ofs [.Event_vload chunk id ofs ev]
        (Val.load_result chunk v)
  | volatile_load_nonvol (chunk m b ofs v)
      (hvol : ge.block_is_volatile b = false)
      (hload : Mem.loadv chunk m (.Vptr b ofs) = some v) :
      VolatileLoad ge chunk m b ofs E0 v

/-- `Events.volatile_store`. -/
inductive VolatileStore (ge : Senv.T) :
    MemoryChunk → Mem → Block → Ptrofs → Val → Trace → Mem → Prop where
  | volatile_store_vol (chunk m b ofs id ev v)
      (hvol : ge.block_is_volatile b = true)
      (hfind : ge.find_symbol id = some b)
      (hmatch : EventvalMatch ge ev (type_of_chunk chunk) (Val.load_result chunk v)) :
      VolatileStore ge chunk m b ofs v [.Event_vstore chunk id ofs ev] m
  | volatile_store_nonvol (chunk m b ofs v m')
      (hvol : ge.block_is_volatile b = false)
      (hstore : Mem.storev chunk m (.Vptr b ofs) v = some m') :
      VolatileStore ge chunk m b ofs v E0 m'

/-- `Events.volatile_load_preserved`, restricted to symbol-environment
    equivalence and independent of external-call properties. -/
theorem volatile_load_preserved {ge₁ ge₂ : Senv.T}
    (heq : Senv.equiv ge₁ ge₂) {chunk m b ofs t v}
    (h : VolatileLoad ge₁ chunk m b ofs t v) :
    VolatileLoad ge₂ chunk m b ofs t v := by
  rcases heq with ⟨hfind, hpub, hvol⟩
  cases h with
  | volatile_load_vol id ev v hv hf hm =>
    exact .volatile_load_vol _ _ _ _ id ev v (by rw [hvol]; exact hv)
      (by rw [hfind]; exact hf) (eventval_match_preserved hpub hfind hm)
  | volatile_load_nonvol v hv hl =>
    exact .volatile_load_nonvol _ _ _ _ v (by rw [hvol]; exact hv) hl

/-- `Events.volatile_store_preserved`. -/
theorem volatile_store_preserved {ge₁ ge₂ : Senv.T}
    (heq : Senv.equiv ge₁ ge₂) {chunk m b ofs v t m'}
    (h : VolatileStore ge₁ chunk m b ofs v t m') :
    VolatileStore ge₂ chunk m b ofs v t m' := by
  rcases heq with ⟨hfind, hpub, hvol⟩
  cases h with
  | volatile_store_vol id ev v hv hf hm =>
    exact .volatile_store_vol _ _ _ _ id ev v (by rw [hvol]; exact hv)
      (by rw [hfind]; exact hf) (eventval_match_preserved hpub hfind hm)
  | volatile_store_nonvol v m' hv hs =>
    exact .volatile_store_nonvol _ _ _ _ v m' (by rw [hvol]; exact hv) hs

/-- Volatile stores produce output traces in both the volatile and ordinary
    cases. -/
theorem volatile_store_output {ge : Senv.T} {chunk m b ofs v t m'}
    (h : VolatileStore ge chunk m b ofs v t m') : output_trace t := by
  cases h <;> simp [E0, output_trace, output_event]

/-! ### External-call wrappers and receptive behavior -/

/-- `Events.volatile_load_sem`: external-call presentation of a volatile
    load.  The input memory is unchanged. -/
inductive VolatileLoadSem (chunk : MemoryChunk) (ge : Senv.T) :
    List Val → Mem → Trace → Val → Mem → Prop where
  | intro (b ofs m t v) (h : VolatileLoad ge chunk m b ofs t v) :
      VolatileLoadSem chunk ge [.Vptr b ofs] m t v m

/-- `Events.volatile_store_sem`: external-call presentation of a volatile
    store.  Its semantic result is `Vundef`. -/
inductive VolatileStoreSem (chunk : MemoryChunk) (ge : Senv.T) :
    List Val → Mem → Trace → Val → Mem → Prop where
  | intro (b ofs m₁ v t m₂) (h : VolatileStore ge chunk m₁ b ofs v t m₂) :
      VolatileStoreSem chunk ge [.Vptr b ofs, v] m₁ t Vundef m₂

/-- Signature used by `volatile_load_sem`, exactly `[Xptr —→
    xtype_of_chunk chunk]` in CompCert notation. -/
def volatile_load_signature (chunk : MemoryChunk) : Signature :=
  ⟨[.Xptr], xtype_of_chunk chunk, cc_default⟩

/-- Signature used by `volatile_store_sem`, exactly
    `[Xptr; xtype_of_chunk chunk —→ Xvoid]`. -/
def volatile_store_signature (chunk : MemoryChunk) : Signature :=
  ⟨[.Xptr, xtype_of_chunk chunk], .Xvoid, cc_default⟩

/-- Well-typed-result obligation for volatile loads. -/
theorem volatile_load_sem_well_typed {chunk ge args m t vres m'}
    (h : VolatileLoadSem chunk ge args m t vres m') :
    Val.has_rettype vres (volatile_load_signature chunk).sig_res := by
  cases h with
  | intro b ofs m t v hload =>
    cases hload with
    | volatile_load_vol => exact Val.load_result_xtype _ _
    | volatile_load_nonvol _v _hv hl =>
      have hl' := Mem.loadv_load chunk b ofs vres m hl
      exact Mem.load_xtype m chunk b (POfs.unsigned ofs) vres hl'

/-- Well-typed-result obligation for volatile stores. -/
theorem volatile_store_sem_well_typed {chunk ge args m t vres m'}
    (h : VolatileStoreSem chunk ge args m t vres m') :
    Val.has_rettype vres (volatile_store_signature chunk).sig_res := by
  cases h
  trivial

/-- Volatile-load external calls emit at most one event. -/
theorem volatile_load_sem_trace_length {chunk ge args m t vres m'}
    (h : VolatileLoadSem chunk ge args m t vres m') : t.length ≤ 1 := by
  cases h with
  | intro _ _ _ _ _ hload => cases hload <;> simp [E0]

/-- Volatile-store external calls emit at most one event. -/
theorem volatile_store_sem_trace_length {chunk ge args m t vres m'}
    (h : VolatileStoreSem chunk ge args m t vres m') : t.length ≤ 1 := by
  cases h with
  | intro _ _ _ _ _ _ hstore => cases hstore <;> simp [E0]

/-- Symbol-environment equivalence preserves volatile-load external-call
    semantics. -/
theorem volatile_load_sem_preserved {ge₁ ge₂ : Senv.T} (heq : Senv.equiv ge₁ ge₂)
    {chunk args m t vres m'} (h : VolatileLoadSem chunk ge₁ args m t vres m') :
    VolatileLoadSem chunk ge₂ args m t vres m' := by
  cases h with
  | intro b ofs m t v hload =>
    exact .intro _ _ _ _ _ (volatile_load_preserved heq hload)

/-- Symbol-environment equivalence preserves volatile-store external-call
    semantics. -/
theorem volatile_store_sem_preserved {ge₁ ge₂ : Senv.T}
    (heq : Senv.equiv ge₁ ge₂) {chunk args m t vres m'}
    (h : VolatileStoreSem chunk ge₁ args m t vres m') :
    VolatileStoreSem chunk ge₂ args m t vres m' := by
  cases h with
  | intro b ofs m₁ v t m₂ hstore =>
    exact .intro _ _ _ _ _ _ (volatile_store_preserved heq hstore)

/-- `Events.volatile_load_extends`. -/
theorem volatile_load_extends {ge : Senv.T} {chunk m b ofs t v m'}
    (hload : VolatileLoad ge chunk m b ofs t v) (hext : Mem.«extends» m m') :
    ∃ v', VolatileLoad ge chunk m' b ofs t v' ∧ Val.lessdef v v' := by
  cases hload with
  | volatile_load_vol id ev v hv hf hm =>
    exact ⟨Val.load_result chunk v,
      .volatile_load_vol chunk m' b ofs id ev v hv hf hm, .lessdef_refl _⟩
  | volatile_load_nonvol v hv hl =>
    obtain ⟨v', hl', hld⟩ := Mem.loadv_extends hext hl (.lessdef_refl _)
    exact ⟨v', .volatile_load_nonvol chunk m' b ofs v' hv hl', hld⟩

/-- `Events.volatile_load_inject`. -/
theorem volatile_load_inject {f : Meminj} {ge₁ ge₂ : Senv.T}
    {chunk m b ofs t v b' ofs' m'} (hs : symbols_inject f ge₁ ge₂)
    (hload : VolatileLoad ge₁ chunk m b ofs t v)
    (ha : Val.inject f (.Vptr b ofs) (.Vptr b' ofs'))
    (hinj : Mem.inject f m m') :
    ∃ v', VolatileLoad ge₂ chunk m' b' ofs' t v' ∧ Val.inject f v v' := by
  cases hload with
  | volatile_load_vol id ev v hv hf hm =>
    cases ha with
    | inject_ptr _ _ _ _ delta hfb heq =>
      obtain ⟨hdelta, hf'⟩ := hs.2.1 id b b' delta hfb hf
      subst delta
      change ofs' = POfs.add ofs POfs.zero at heq
      rw [POfs.add_zero] at heq
      have hofs : ofs' = ofs := heq
      subst ofs'
      obtain ⟨v₂, hm₂, hi₂⟩ := eventval_match_inject_2 hs hm
      refine ⟨Val.load_result chunk v₂, ?_, Val.load_result_inject f chunk v v₂ hi₂⟩
      exact .volatile_load_vol chunk m' b' ofs id ev v₂
        (by rw [hs.2.2.2 b b' 0 hfb]; exact hv) hf' hm₂
  | volatile_load_nonvol v hv hl =>
    obtain ⟨v', hl', hi'⟩ := Mem.loadv_inject hinj hl ha
    cases ha with
    | inject_ptr _ _ _ _ delta hfb _ =>
      exact ⟨v', .volatile_load_nonvol chunk m' b' ofs' v'
        (by rw [hs.2.2.2 b b' delta hfb]; exact hv) hl', hi'⟩

/-- `Events.volatile_load_receptive`. -/
theorem volatile_load_receptive {ge : Senv.T} {chunk m b ofs t₁ t₂ v₁}
    (hload : VolatileLoad ge chunk m b ofs t₁ v₁)
    (hmatch : MatchTraces ge t₁ t₂) :
    ∃ v₂, VolatileLoad ge chunk m b ofs t₂ v₂ := by
  cases hload with
  | volatile_load_vol id ev v hv hf hem =>
    cases hmatch with
    | match_traces_vload _ _ _ _ ev₂ _ hv₂ hty =>
      obtain ⟨v₂, hem₂⟩ :=
        eventval_match_receptive hem (eventval_match_valid hem) hv₂ hty
      exact ⟨Val.load_result chunk v₂,
        .volatile_load_vol chunk m b ofs id ev₂ v₂ hv hf hem₂⟩
  | volatile_load_nonvol v hv hl =>
    refine ⟨v₁, ?_⟩
    cases hmatch
    exact .volatile_load_nonvol chunk m b ofs v₁ hv hl

/-- `Events.volatile_store_receptive`: because stores emit only output events,
    a matching trace is necessarily identical. -/
theorem volatile_store_receptive {ge : Senv.T} {chunk m b ofs v t₁ m₁ t₂}
    (hstore : VolatileStore ge chunk m b ofs v t₁ m₁)
    (hmatch : MatchTraces ge t₁ t₂) : t₁ = t₂ :=
  match_traces_output_determ hmatch (volatile_store_output hstore)

/-- Receptiveness obligation for `VolatileLoadSem`. -/
theorem volatile_load_sem_receptive {chunk ge args m t₁ vres₁ m₁ t₂}
    (h : VolatileLoadSem chunk ge args m t₁ vres₁ m₁)
    (hm : MatchTraces ge t₁ t₂) :
    ∃ vres₂ m₂, VolatileLoadSem chunk ge args m t₂ vres₂ m₂ := by
  cases h with
  | intro b ofs m t₁ v hload =>
    obtain ⟨v₂, hload₂⟩ := volatile_load_receptive hload hm
    exact ⟨v₂, m, .intro b ofs m t₂ v₂ hload₂⟩

/-- Receptiveness obligation for `VolatileStoreSem`. -/
theorem volatile_store_sem_receptive {chunk ge args m t₁ vres₁ m₁ t₂}
    (h : VolatileStoreSem chunk ge args m t₁ vres₁ m₁)
    (hm : MatchTraces ge t₁ t₂) :
    ∃ vres₂ m₂, VolatileStoreSem chunk ge args m t₂ vres₂ m₂ := by
  have ht : t₁ = t₂ := by
    cases h with
    | intro _ _ _ _ _ _ hstore => exact volatile_store_receptive hstore hm
  subst t₂
  exact ⟨vres₁, m₁, h⟩

/-- Determinism support for volatile loads. -/
theorem volatile_load_determ {ge : Senv.T} {chunk m b ofs t₁ v₁ t₂ v₂}
    (h₁ : VolatileLoad ge chunk m b ofs t₁ v₁)
    (h₂ : VolatileLoad ge chunk m b ofs t₂ v₂) :
    MatchTraces ge t₁ t₂ ∧ (t₁ = t₂ → v₁ = v₂) := by
  cases h₁ with
  | volatile_load_vol id₁ ev₁ x₁ hv₁ hf₁ hm₁ =>
    cases h₂ with
    | volatile_load_vol id₂ ev₂ x₂ hv₂ hf₂ hm₂ =>
      have hid : id₁ = id₂ := ge.find_symbol_injective hf₁ hf₂
      subst id₂
      constructor
      · exact .match_traces_vload chunk id₁ ofs ev₁ ev₂
          (eventval_match_valid hm₁) (eventval_match_valid hm₂)
          (eventval_match_same_type hm₁ hm₂)
      · intro ht
        have hev : ev₁ = ev₂ := by simpa using ht
        subst ev₂
        rw [eventval_match_determ_1 hm₁ hm₂]
    | volatile_load_nonvol _ hv₂ _ => simp_all
  | volatile_load_nonvol x₁ hv₁ hl₁ =>
    cases h₂ with
    | volatile_load_vol _ _ _ hv₂ _ _ => simp_all
    | volatile_load_nonvol x₂ _ hl₂ =>
      have hx : v₁ = v₂ := Option.some.inj (hl₁.symm.trans hl₂)
      exact ⟨.match_traces_E0, fun _ => hx⟩

/-- Determinism support for volatile stores. -/
theorem volatile_store_determ {ge : Senv.T} {chunk m b ofs v t₁ m₁ t₂ m₂}
    (h₁ : VolatileStore ge chunk m b ofs v t₁ m₁)
    (h₂ : VolatileStore ge chunk m b ofs v t₂ m₂) :
    MatchTraces ge t₁ t₂ ∧ (t₁ = t₂ → m₁ = m₂) := by
  cases h₁ with
  | volatile_store_vol id₁ ev₁ _ hv₁ hf₁ hm₁ =>
    cases h₂ with
    | volatile_store_vol id₂ ev₂ _ hv₂ hf₂ hm₂ =>
      have hid : id₁ = id₂ := ge.find_symbol_injective hf₁ hf₂
      have hev : ev₁ = ev₂ := eventval_match_determ_2 hm₁ hm₂
      subst id₂; subst ev₂
      exact ⟨.match_traces_vstore chunk id₁ ofs ev₁, fun _ => rfl⟩
    | volatile_store_nonvol _ _ hv₂ _ => simp_all
  | volatile_store_nonvol _ m₁ hv₁ hs₁ =>
    cases h₂ with
    | volatile_store_vol _ _ _ hv₂ _ _ => simp_all
    | volatile_store_nonvol _ m₂ _ hs₂ =>
      have hm : m₁ = m₂ := Option.some.inj (hs₁.symm.trans hs₂)
      exact ⟨.match_traces_E0, fun _ => hm⟩

/-! ## External-call semantics and protected locations -/

/-- `Events.extcall_sem`: the common semantic signature of an external call,
    relating its symbol environment, arguments and input memory to a trace,
    result, and output memory. -/
abbrev ExtcallSem : Type :=
  Senv.T → List Val → Mem → Trace → Val → Mem → Prop

/-- `Events.loc_out_of_bounds`: a location absent from the maximally
    permitted footprint of a memory state. -/
def loc_out_of_bounds (m : Mem) (b : Block) (ofs : Int) : Prop :=
  ¬Mem.perm m b ofs .Max .Nonempty

/-- `Events.loc_not_writable`: a location without maximal write permission. -/
def loc_not_writable (m : Mem) (b : Block) (ofs : Int) : Prop :=
  ¬Mem.perm m b ofs .Max .Writable

/-- `Events.volatile_store_readonly`: volatile stores leave memory unchanged;
    ordinary stores change only locations that had maximal write permission
    in the input memory. -/
theorem volatile_store_readonly {ge : Senv.T} {chunk m₁ b ofs v t m₂}
    (hstore : VolatileStore ge chunk m₁ b ofs v t m₂) :
    Mem.unchanged_on (loc_not_writable m₁) m₁ m₂ := by
  cases hstore with
  | volatile_store_vol => exact Mem.unchanged_on_refl _ _
  | volatile_store_nonvol v m₂ _ hs =>
    apply Mem.storev_unchanged_on (loc_not_writable m₁) hs
    intro i hi₁ hi₂ hnw
    apply hnw
    have hs' := Mem.storev_store chunk b ofs v m₁ m₂ hs
    have hva := Mem.store_valid_access_3 chunk m₁ b (POfs.unsigned ofs) v m₂ hs'
    exact Mem.perm_cur_max m₁ b i .Writable (hva.1 i ⟨hi₁, hi₂⟩)

/-- `Events.unchanged_on_readonly`: protected non-writable bytes can be read
    back unchanged from the input memory. -/
theorem unchanged_on_readonly {m₁ m₂ : Mem} {b : Block} {ofs n : Int}
    {bytes : List Memval}
    (hu : Mem.unchanged_on (loc_not_writable m₁) m₁ m₂)
    (hvb : Mem.valid_block m₁ b)
    (hload : Mem.loadbytes m₂ b ofs n = some bytes)
    (hnw : ∀ i, ofs ≤ i ∧ i < ofs + n →
      ¬Mem.perm m₁ b i .Max .Writable) :
    Mem.loadbytes m₁ b ofs n = some bytes := by
  exact Mem.loadbytes_unchanged_on hu hvb hload
    (fun i hi₁ hi₂ => hnw i ⟨hi₁, hi₂⟩)

/-- `Events.loc_unmapped`: a source location whose block has no image under
    the memory injection.  The offset is intentionally irrelevant, matching
    CompCert's predicate shape for `Mem.unchanged_on`. -/
def loc_unmapped (f : Meminj) (b : Block) (_ofs : Int) : Prop :=
  f b = none

/-- `Events.loc_out_of_reach`: a target location that cannot be reached from
    any maximally valid source location through `f`. -/
def loc_out_of_reach (f : Meminj) (m : Mem) (b : Block) (ofs : Int) : Prop :=
  ∀ b₀ delta, f b₀ = some (b, delta) →
    ¬Mem.perm m b₀ (ofs - delta) .Max .Nonempty

/-- `Events.volatile_store_extends`. -/
theorem volatile_store_extends {ge : Senv.T} {chunk m₁ b ofs v t m₂ m₁' v'}
    (hstore : VolatileStore ge chunk m₁ b ofs v t m₂)
    (hext : Mem.«extends» m₁ m₁') (hld : Val.lessdef v v') :
    ∃ m₂', VolatileStore ge chunk m₁' b ofs v' t m₂' ∧
      Mem.«extends» m₂ m₂' ∧
      Mem.unchanged_on (loc_out_of_bounds m₁) m₁' m₂' := by
  cases hstore with
  | volatile_store_vol id ev v hv hf hm =>
    refine ⟨m₁', ?_, hext, Mem.unchanged_on_refl _ _⟩
    exact .volatile_store_vol chunk m₁' b ofs id ev v' hv hf
      (eventval_match_lessdef hm (Val.load_result_lessdef chunk v v' hld))
  | volatile_store_nonvol v m₂ hv hs =>
    obtain ⟨m₂', hs', hext'⟩ :=
      Mem.storev_extends hext hs (.lessdef_refl _) hld
    refine ⟨m₂', .volatile_store_nonvol chunk m₁' b ofs v' m₂' hv hs', hext', ?_⟩
    apply Mem.storev_unchanged_on (loc_out_of_bounds m₁) hs'
    intro i hi₁ hi₂ hout
    apply hout
    have hs₀ := Mem.storev_store chunk b ofs v m₁ m₂ hs
    have hva := Mem.store_valid_access_3 chunk m₁ b (POfs.unsigned ofs) v m₂ hs₀
    exact Mem.perm_implies m₁ b i .Max .Writable .Nonempty
      (Mem.perm_cur_max m₁ b i .Writable (hva.1 i ⟨hi₁, hi₂⟩))
      (.perm_any_N _)

/-- `Events.volatile_store_inject`. -/
theorem volatile_store_inject {f : Meminj} {ge₁ ge₂ : Senv.T}
    {chunk m₁ b ofs v t m₂ m₁' b' ofs' v'}
    (hs : symbols_inject f ge₁ ge₂)
    (hstore : VolatileStore ge₁ chunk m₁ b ofs v t m₂)
    (ha : Val.inject f (.Vptr b ofs) (.Vptr b' ofs'))
    (hv : Val.inject f v v') (hinj : Mem.inject f m₁ m₁') :
    ∃ m₂', VolatileStore ge₂ chunk m₁' b' ofs' v' t m₂' ∧
      Mem.inject f m₂ m₂' ∧
      Mem.unchanged_on (loc_unmapped f) m₁ m₂ ∧
      Mem.unchanged_on (loc_out_of_reach f m₁) m₁' m₂' := by
  cases hstore with
  | volatile_store_vol id ev v hvol hfind hmatch =>
    cases ha with
    | inject_ptr _ _ _ _ delta hfb heq =>
      obtain ⟨hdelta, hfind'⟩ := hs.2.1 id b b' delta hfb hfind
      subst delta
      change ofs' = POfs.add ofs POfs.zero at heq
      rw [POfs.add_zero] at heq
      have hofs : ofs' = ofs := heq
      subst ofs'
      refine ⟨m₁', ?_, hinj, Mem.unchanged_on_refl _ _, Mem.unchanged_on_refl _ _⟩
      exact .volatile_store_vol chunk m₁' b' ofs id ev v'
        (by rw [hs.2.2.2 b b' 0 hfb]; exact hvol) hfind'
        (eventval_match_inject hs hmatch (Val.load_result_inject f chunk v v' hv))
  | volatile_store_nonvol v m₂ hvol hraw =>
    obtain ⟨m₂', hraw', hinj'⟩ := Mem.storev_mapped_inject hinj hraw ha hv
    cases ha with
    | inject_ptr _ _ _ _ delta hfb heq =>
      refine ⟨m₂', .volatile_store_nonvol chunk m₁' b' ofs' v'
        m₂' (by rw [hs.2.2.2 b b' delta hfb]; exact hvol) hraw', hinj', ?_, ?_⟩
      · apply Mem.storev_unchanged_on (loc_unmapped f) hraw
        intro _ _ _ hunmapped
        unfold loc_unmapped at hunmapped
        rw [hfb] at hunmapped
        contradiction
      · apply Mem.storev_unchanged_on (loc_out_of_reach f m₁) hraw'
        intro i hi₁ hi₂ hout
        apply hout b delta hfb
        have hs₀ := Mem.storev_store chunk b ofs v m₁ m₂ hraw
        have hva := Mem.store_valid_access_3 chunk m₁ b (POfs.unsigned ofs) v m₂ hs₀
        have hadd : POfs.unsigned ofs' = POfs.unsigned ofs + delta := by
          rw [heq]
          exact Mem.address_inject hinj
            (hva.1 _ (by have := size_chunk_pos chunk; omega)) hfb
        have hpw : Mem.perm m₁ b (i - delta) .Cur .Writable :=
          hva.1 (i - delta) (by rw [hadd] at hi₁ hi₂; omega)
        exact Mem.perm_implies m₁ b (i - delta) .Max .Writable .Nonempty
          (Mem.perm_cur_max m₁ b (i - delta) .Writable hpw) (.perm_any_N _)

/-- `Events.inject_separated`: every mapping newly introduced in `f'` joins
    a source and target block that were both invalid in the original
    memories. -/
def inject_separated (f f' : Meminj) (m₁ m₂ : Mem) : Prop :=
  ∀ b₁ b₂ delta, f b₁ = none → f' b₁ = some (b₂, delta) →
    ¬Mem.valid_block m₁ b₁ ∧ ¬Mem.valid_block m₂ b₂

/-- `Events.extcall_properties`: the complete CompCert contract required of
    an external-call semantics.  The fields preserve the original order and
    quantify over the same values, memories, traces, and injections as the Coq
    record. -/
structure ExtcallProperties (sem : ExtcallSem) (sg : Signature) : Prop where
  /-- The return value agrees with the result type in the signature. -/
  ec_well_typed : ∀ ge vargs m₁ t vres m₂,
    sem ge vargs m₁ t vres m₂ → Val.has_rettype vres sg.sig_res
  /-- Semantics is invariant under symbol-environment equivalence. -/
  ec_symbols_preserved : ∀ ge₁ ge₂ vargs m₁ t vres m₂,
    Senv.equiv ge₁ ge₂ → sem ge₁ vargs m₁ t vres m₂ →
      sem ge₂ vargs m₁ t vres m₂
  /-- External calls do not invalidate allocated blocks. -/
  ec_valid_block : ∀ ge vargs m₁ t vres m₂ b,
    sem ge vargs m₁ t vres m₂ → Mem.valid_block m₁ b →
      Mem.valid_block m₂ b
  /-- External calls cannot increase maximal permissions on existing blocks. -/
  ec_max_perm : ∀ ge vargs m₁ t vres m₂ b ofs p,
    sem ge vargs m₁ t vres m₂ → Mem.valid_block m₁ b →
      Mem.perm m₂ b ofs .Max p → Mem.perm m₁ b ofs .Max p
  /-- Locations lacking maximal write permission retain readable bytes. -/
  ec_readonly : ∀ ge vargs m₁ t vres m₂ b ofs n bytes,
    sem ge vargs m₁ t vres m₂ → Mem.valid_block m₁ b →
      Mem.loadbytes m₂ b ofs n = some bytes →
      (∀ i, ofs ≤ i ∧ i < ofs + n → ¬Mem.perm m₁ b i .Max .Writable) →
      Mem.loadbytes m₁ b ofs n = some bytes
  /-- External calls commute with memory extension. -/
  ec_mem_extends : ∀ ge vargs m₁ t vres m₂ m₁' vargs',
    sem ge vargs m₁ t vres m₂ → Mem.«extends» m₁ m₁' →
      Val.lessdef_list vargs vargs' →
      ∃ vres' m₂', sem ge vargs' m₁' t vres' m₂' ∧
        Val.lessdef vres vres' ∧ Mem.«extends» m₂ m₂' ∧
        Mem.unchanged_on (loc_out_of_bounds m₁) m₁' m₂'
  /-- External calls commute with memory injection, allowing a separated
      extension of the injection for newly allocated blocks. -/
  ec_mem_inject : ∀ ge₁ ge₂ vargs m₁ t vres m₂ f m₁' vargs',
    symbols_inject f ge₁ ge₂ → sem ge₁ vargs m₁ t vres m₂ →
      Mem.inject f m₁ m₁' → Val.inject_list f vargs vargs' →
      ∃ f' vres' m₂', sem ge₂ vargs' m₁' t vres' m₂' ∧
        Val.inject f' vres vres' ∧ Mem.inject f' m₂ m₂' ∧
        Mem.unchanged_on (loc_unmapped f) m₁ m₂ ∧
        Mem.unchanged_on (loc_out_of_reach f m₁) m₁' m₂' ∧
        inject_incr f f' ∧ inject_separated f f' m₁ m₁'
  /-- An external call emits at most one event. -/
  ec_trace_length : ∀ ge vargs m t vres m',
    sem ge vargs m t vres m' → t.length ≤ 1
  /-- Semantics is receptive to a matching result-bearing trace. -/
  ec_receptive : ∀ ge vargs m t₁ vres₁ m₁ t₂,
    sem ge vargs m t₁ vres₁ m₁ → MatchTraces ge t₁ t₂ →
      ∃ vres₂ m₂, sem ge vargs m t₂ vres₂ m₂
  /-- Results are deterministic whenever the traces themselves agree, and
      arbitrary executions always produce matching traces. -/
  ec_determ : ∀ ge vargs m t₁ vres₁ m₁ t₂ vres₂ m₂,
    sem ge vargs m t₁ vres₁ m₁ → sem ge vargs m t₂ vres₂ m₂ →
      MatchTraces ge t₁ t₂ ∧
        (t₁ = t₂ → vres₁ = vres₂ ∧ m₁ = m₂)

/-- An invalid block is out of bounds at every offset. -/
theorem loc_out_of_bounds_of_invalid {m : Mem} {b : Block}
    (h : ¬Mem.valid_block m b) (ofs : Int) : loc_out_of_bounds m b ofs := by
  intro hp
  exact h (Mem.perm_valid_block m b ofs .Max .Nonempty hp)

/-- `loc_unmapped` is independent of its offset argument. -/
theorem loc_unmapped_offset {f : Meminj} {b : Block} {ofs₁ ofs₂ : Int} :
    loc_unmapped f b ofs₁ ↔ loc_unmapped f b ofs₂ := by
  rfl

/-- `Events.volatile_load_ok`: volatile loads satisfy the complete external
    call contract. -/
theorem volatile_load_ok (chunk : MemoryChunk) :
    ExtcallProperties (VolatileLoadSem chunk) (volatile_load_signature chunk) := by
  refine {
    ec_well_typed := fun _ _ _ _ _ _ h => volatile_load_sem_well_typed h
    ec_symbols_preserved := fun _ _ _ _ _ _ _ heq h =>
      volatile_load_sem_preserved heq h
    ec_valid_block := ?_
    ec_max_perm := ?_
    ec_readonly := ?_
    ec_mem_extends := ?_
    ec_mem_inject := ?_
    ec_trace_length := fun _ _ _ _ _ _ h => volatile_load_sem_trace_length h
    ec_receptive := fun _ _ _ _ _ _ _ h hm =>
      volatile_load_sem_receptive h hm
    ec_determ := ?_ }
  · intro _ _ _ _ _ _ b h hv
    cases h
    exact hv
  · intro _ _ _ _ _ _ _ _ _ h _ hp
    cases h
    exact hp
  · intro _ _ _ _ _ _ _ _ _ _ h _ hl _
    cases h
    exact hl
  · intro ge _ _ t _ _ m' args' h hext hargs
    cases h with
    | intro b ofs m _ v hload =>
      cases hargs with
      | lessdef_list_cons ha htail =>
        cases ha with
        | lessdef_refl =>
          cases htail with
          | lessdef_list_nil =>
            obtain ⟨v', hload', hv'⟩ := volatile_load_extends hload hext
            exact ⟨v', m', .intro b ofs m' t v' hload', hv', hext,
              Mem.unchanged_on_refl _ _⟩
  · intro ge₁ ge₂ _ _ t _ _ f m' args' hs h hinj hargs
    cases h with
    | intro b ofs m _ v hload =>
      cases hargs with
      | inject_list_cons ha htail =>
        cases ha with
        | inject_ptr b _ b' ofs' delta hfb heq =>
          cases htail with
          | inject_list_nil =>
            have ha' : Val.inject f (.Vptr b ofs) (.Vptr b' ofs') :=
              .inject_ptr b ofs b' ofs' delta hfb heq
            obtain ⟨v', hload', hv'⟩ := volatile_load_inject hs hload ha' hinj
            refine ⟨f, v', m', .intro _ _ _ _ _ hload', hv', hinj,
              Mem.unchanged_on_refl _ _, Mem.unchanged_on_refl _ _,
              inject_incr_refl f, ?_⟩
            intro b₁ b₂ delta hnone hsome
            rw [hnone] at hsome
            contradiction
  · intro _ _ _ _ _ _ _ _ _ h₁ h₂
    cases h₁ with
    | intro b ofs m t₁ v₁ hl₁ =>
      cases h₂ with
      | intro _ _ _ t₂ v₂ hl₂ =>
        obtain ⟨hm, hd⟩ := volatile_load_determ hl₁ hl₂
        exact ⟨hm, fun ht => ⟨hd ht, rfl⟩⟩

/-- `Events.volatile_store_ok`: volatile stores satisfy the complete external
    call contract. -/
theorem volatile_store_ok (chunk : MemoryChunk) :
    ExtcallProperties (VolatileStoreSem chunk) (volatile_store_signature chunk) := by
  refine {
    ec_well_typed := fun _ _ _ _ _ _ h => volatile_store_sem_well_typed h
    ec_symbols_preserved := fun _ _ _ _ _ _ _ heq h =>
      volatile_store_sem_preserved heq h
    ec_valid_block := ?_
    ec_max_perm := ?_
    ec_readonly := ?_
    ec_mem_extends := ?_
    ec_mem_inject := ?_
    ec_trace_length := fun _ _ _ _ _ _ h => volatile_store_sem_trace_length h
    ec_receptive := fun _ _ _ _ _ _ _ h hm =>
      volatile_store_sem_receptive h hm
    ec_determ := ?_ }
  · intro _ _ _ _ _ _ b h hv
    cases h with
    | intro _ _ _ _ _ _ hs =>
      cases hs with
      | volatile_store_vol => exact hv
      | volatile_store_nonvol _ m₂ _ hstore =>
        exact Mem.store_valid_block_1 chunk _ _ _ _ _
          (Mem.storev_store chunk _ _ _ _ _ hstore) b hv
  · intro _ _ _ _ _ _ b ofs p h _ hp
    cases h with
    | intro _ _ _ _ _ _ hs =>
      cases hs with
      | volatile_store_vol => exact hp
      | volatile_store_nonvol _ m₂ _ hstore =>
        exact Mem.perm_store_2 chunk _ _ _ _ _
          (Mem.storev_store chunk _ _ _ _ _ hstore) b ofs .Max p hp
  · intro _ _ _ _ _ _ b ofs n bytes h hv hl hnw
    cases h with
    | intro _ _ _ _ _ _ hs =>
      exact unchanged_on_readonly (volatile_store_readonly hs) hv hl hnw
  · intro ge _ _ t _ _ m' args' h hext hargs
    cases h with
    | intro b ofs m v _ m₂ hstore =>
      cases hargs with
      | lessdef_list_cons ha htail =>
        cases ha with
        | lessdef_refl =>
          cases htail with
          | lessdef_list_cons hv hnil =>
            cases hnil with
            | lessdef_list_nil =>
              obtain ⟨m₂', hs', hext', hu⟩ :=
                volatile_store_extends hstore hext hv
              exact ⟨Vundef, m₂', .intro b ofs m' _ t m₂' hs',
                .lessdef_refl _, hext', hu⟩
  · intro ge₁ ge₂ _ _ t _ _ f m' args' hsym h hinj hargs
    cases h with
    | intro b ofs m v _ m₂ hstore =>
      cases hargs with
      | inject_list_cons ha htail =>
        cases ha with
        | inject_ptr b _ b' ofs' delta hfb heq =>
          cases htail with
          | inject_list_cons hv hnil =>
            cases hnil with
            | inject_list_nil =>
              have ha' : Val.inject f (.Vptr b ofs) (.Vptr b' ofs') :=
                .inject_ptr b ofs b' ofs' delta hfb heq
              obtain ⟨m₂', hs', hinj', hu₁, hu₂⟩ :=
                volatile_store_inject hsym hstore ha' hv hinj
              refine ⟨f, Vundef, m₂', .intro _ _ _ _ _ _ hs',
                .val_inject_undef _, hinj', hu₁, hu₂, inject_incr_refl f, ?_⟩
              intro b₁ b₂ delta hnone hsome
              rw [hnone] at hsome
              contradiction
  · intro _ _ _ _ _ _ _ _ _ h₁ h₂
    cases h₁ with
    | intro b ofs m v t₁ m₁ hs₁ =>
      cases h₂ with
      | intro _ _ _ _ t₂ m₂ hs₂ =>
        obtain ⟨hm, hd⟩ := volatile_store_determ hs₁ hs₂
        exact ⟨hm, fun ht => ⟨rfl, hd ht⟩⟩

/-! ## Dynamic allocation -/

/-- `Events.extcall_malloc_sem`: allocation reserves a hidden pointer-sized
    header immediately before the returned block and stores the requested size
    there. -/
inductive ExtcallMallocSem (_ge : Senv.T) :
    List Val → Mem → Trace → Val → Mem → Prop where
  | intro (sz : Ptrofs) (m m' : Mem) (b : Block) (m'' : Mem)
      (ha : Mem.alloc m (-(size_chunk Mptr)) (POfs.unsigned sz) = (m', b))
      (hs : Mem.store Mptr m' b (-(size_chunk Mptr)) (Vptrofs sz) = some m'') :
      ExtcallMallocSem _ge [Vptrofs sz] m E0 (.Vptr b POfs.zero) m''

/-- Signature of the malloc external call. -/
def extcall_malloc_signature : Signature :=
  ⟨[Xsize_t], .Xptr, cc_default⟩

/-- Malloc always returns a value of pointer return type. -/
theorem extcall_malloc_sem_well_typed {ge args m t vres m'}
    (h : ExtcallMallocSem ge args m t vres m') :
    Val.has_rettype vres extcall_malloc_signature.sig_res := by
  cases h
  trivial

/-- Malloc does not inspect the symbol environment. -/
theorem extcall_malloc_sem_preserved {ge₁ ge₂ : Senv.T} {args m t vres m'}
    (_heq : Senv.equiv ge₁ ge₂)
    (h : ExtcallMallocSem ge₁ args m t vres m') :
    ExtcallMallocSem ge₂ args m t vres m' := by
  cases h
  constructor <;> assumption

/-- Malloc is silent. -/
theorem extcall_malloc_sem_trace_length {ge args m t vres m'}
    (h : ExtcallMallocSem ge args m t vres m') : t.length ≤ 1 := by
  cases h
  simp [E0]

/-- Malloc is receptive because its only trace is empty. -/
theorem extcall_malloc_sem_receptive {ge args m t₁ vres m' t₂}
    (h : ExtcallMallocSem ge args m t₁ vres m')
    (hm : MatchTraces ge t₁ t₂) :
    ∃ vres' m'', ExtcallMallocSem ge args m t₂ vres' m'' := by
  cases h
  rename_i sz mallocMem b ha hs
  cases hm
  exact ⟨.Vptr b POfs.zero, m',
    .intro sz m mallocMem b m' ha hs⟩

/-- Allocation followed by its header store changes only the fresh block. -/
theorem extcall_malloc_unchanged {P : Block → Int → Prop}
    {m : Mem} {lo hi : Int} {v : Val} {m' : Mem} {b : Block} {m'' : Mem}
    (ha : Mem.alloc m lo hi = (m', b))
    (hs : Mem.store Mptr m' b lo v = some m'') :
    Mem.unchanged_on P m m'' := by
  have hu := Mem.unchanged_on_trans
    (Mem.alloc_unchanged_on (fun b₁ _ => b₁ ≠ b) ha)
    (Mem.store_unchanged_on (fun b₁ _ => b₁ ≠ b) hs
      (fun _ _ _ hneq => hneq rfl))
  constructor
  · exact hu.unchanged_on_nextblock
  · intro b₁ ofs k p _ hv
    apply hu.unchanged_on_perm b₁ ofs k p
    · intro heq
      subst b₁
      exact Mem.fresh_block_alloc m lo hi m' b ha hv
    · exact hv
  · intro b₁ ofs _ hp
    apply hu.unchanged_on_contents b₁ ofs
    · intro heq
      subst b₁
      exact Mem.fresh_block_alloc m lo hi m' b ha
        (Mem.perm_valid_block m b ofs .Cur .Readable hp)
    · exact hp

theorem extcall_malloc_valid_block {ge args m t vres m' b}
    (h : ExtcallMallocSem ge args m t vres m')
    (hv : Mem.valid_block m b) : Mem.valid_block m' b := by
  cases h
  rename_i sz ma fresh ha hs
  exact Mem.store_valid_block_1 Mptr ma fresh (-(size_chunk Mptr))
    (Vptrofs sz) m' hs b (Mem.valid_block_alloc m _ _ ma fresh ha b hv)

theorem extcall_malloc_max_perm {ge args m t vres m' b ofs p}
    (h : ExtcallMallocSem ge args m t vres m')
    (hv : Mem.valid_block m b) (hp : Mem.perm m' b ofs .Max p) :
    Mem.perm m b ofs .Max p := by
  cases h
  rename_i sz ma fresh ha hs
  have hpma := Mem.perm_store_2 Mptr ma fresh (-(size_chunk Mptr))
    (Vptrofs sz) m' hs b ofs .Max p hp
  have hne : b ≠ fresh := Mem.valid_not_valid_diff m b fresh hv
    (Mem.fresh_block_alloc m _ _ ma fresh ha)
  simpa [hne] using Mem.perm_alloc_inv m _ _ ma fresh ha b ofs .Max p hpma

theorem extcall_malloc_readonly {ge args m t vres m' b ofs n bytes}
    (h : ExtcallMallocSem ge args m t vres m')
    (hv : Mem.valid_block m b)
    (hl : Mem.loadbytes m' b ofs n = some bytes)
    (hnw : ∀ i, ofs ≤ i ∧ i < ofs + n → ¬Mem.perm m b i .Max .Writable) :
    Mem.loadbytes m b ofs n = some bytes := by
  cases h
  rename_i sz ma fresh ha hs
  exact unchanged_on_readonly (extcall_malloc_unchanged ha hs) hv hl hnw

theorem extcall_malloc_determ {ge args m t₁ v₁ m₁ t₂ v₂ m₂}
    (h₁ : ExtcallMallocSem ge args m t₁ v₁ m₁)
    (h₂ : ExtcallMallocSem ge args m t₂ v₂ m₂) :
    MatchTraces ge t₁ t₂ ∧ (t₁ = t₂ → v₁ = v₂ ∧ m₁ = m₂) := by
  cases h₁
  rename_i sz₁ ma₁ b₁ ha₁ hs₁
  generalize heqargs : [Vptrofs sz₁] = args₂ at h₂
  cases h₂
  rename_i sz₂ ma₂ b₂ ha₂ hs₂
  have harg : Vptrofs sz₁ = Vptrofs sz₂ := by
    simpa using congrArg List.head? heqargs
  have hsz : sz₁ = sz₂ := by
    simpa [Vptrofs, Archi.ptr64, POfs.to_int64_eq] using harg
  have ha₂' : Mem.alloc m (-(size_chunk Mptr)) (POfs.unsigned sz₁) =
      (ma₂, b₂) := by simpa [hsz] using ha₂
  have halloc : (ma₁, b₁) = (ma₂, b₂) := ha₁.symm.trans ha₂'
  have hma : ma₁ = ma₂ := congrArg Prod.fst halloc
  have hb : b₁ = b₂ := congrArg Prod.snd halloc
  have hs₂' : Mem.store Mptr ma₁ b₁ (-(size_chunk Mptr))
      (Vptrofs sz₁) = some m₂ := by simpa [hma, hb, hsz] using hs₂
  have hm : m₁ = m₂ := Option.some.inj (hs₁.symm.trans hs₂')
  exact ⟨.match_traces_E0, fun _ => ⟨by simp [hb], hm⟩⟩

theorem extcall_malloc_extends {ge args m t vres m₂ m' args'}
    (h : ExtcallMallocSem ge args m t vres m₂)
    (hext : Mem.«extends» m m') (hargs : Val.lessdef_list args args') :
    ∃ vres' m₂', ExtcallMallocSem ge args' m' t vres' m₂' ∧
      Val.lessdef vres vres' ∧ Mem.«extends» m₂ m₂' ∧
      Mem.unchanged_on (loc_out_of_bounds m) m' m₂' := by
  cases h
  rename_i sz ma b ha hs
  cases hargs with
  | lessdef_list_cons hv hnil =>
    cases hnil with
    | lessdef_list_nil =>
      cases hv with
      | lessdef_refl =>
        obtain ⟨ma', ha', hext'⟩ := Mem.alloc_extends hext ha
          (Int.le_refl _) (Int.le_refl _)
        obtain ⟨m₂', hs', hext₂⟩ :=
          Mem.store_within_extends hext' hs (.lessdef_refl _)
        exact ⟨.Vptr b POfs.zero, m₂', .intro sz m' ma' b m₂' ha' hs',
          .lessdef_refl _, hext₂, extcall_malloc_unchanged ha' hs'⟩

theorem extcall_malloc_inject {ge₁ ge₂ args m t vres m₂ f m' args'}
    (_hsym : symbols_inject f ge₁ ge₂)
    (h : ExtcallMallocSem ge₁ args m t vres m₂)
    (hinj : Mem.inject f m m') (hargs : Val.inject_list f args args') :
    ∃ f' vres' m₂', ExtcallMallocSem ge₂ args' m' t vres' m₂' ∧
      Val.inject f' vres vres' ∧ Mem.inject f' m₂ m₂' ∧
      Mem.unchanged_on (loc_unmapped f) m m₂ ∧
      Mem.unchanged_on (loc_out_of_reach f m) m' m₂' ∧
      inject_incr f f' ∧ inject_separated f f' m m' := by
  cases h
  rename_i sz ma b ha hstore
  cases hargs with
  | inject_list_cons hv hnil =>
    cases hnil with
    | inject_list_nil =>
      simp [Vptrofs, Archi.ptr64, POfs.to_int64_eq] at hv
      cases hv
      obtain ⟨f', ma', b', ha', hinj', hincr, hfb, hpres⟩ :=
        Mem.alloc_parallel_inject hinj ha (Int.le_refl _) (Int.le_refl _)
      have hv' : Val.inject f' (Vptrofs sz) (Vptrofs sz) := by
        unfold Vptrofs
        split <;> constructor
      obtain ⟨m₂', hs', hinj₂⟩ :=
        Mem.store_mapped_inject hinj' hstore hfb hv'
      have hs₂ : Mem.store Mptr ma' b' (-(size_chunk Mptr))
          (Vptrofs sz) = some m₂' := by simpa using hs'
      have hsem : ExtcallMallocSem ge₂ [Vptrofs sz] m' E0
          (.Vptr b' POfs.zero) m₂' := .intro sz m' ma' b' m₂' ha' hs₂
      refine ⟨f', .Vptr b' POfs.zero, m₂',
        ?_, ?_, hinj₂,
        extcall_malloc_unchanged ha hstore,
        extcall_malloc_unchanged ha' hs₂, hincr, ?_⟩
      · simpa [Vptrofs, Archi.ptr64, POfs.to_int64_eq] using hsem
      · exact .inject_ptr b POfs.zero b' POfs.zero 0 hfb
          (by change POfs.zero = POfs.add POfs.zero POfs.zero
              rw [POfs.add_zero])
      · intro x y d hold hnew
        have hx : x = b := by
          by_cases he : x = b
          · exact he
          ·
            have heq := hpres x he
            rw [heq, hold] at hnew
            contradiction
        subst x
        have hpair : (b', 0) = (y, d) := by simpa [hfb] using hnew
        have hy : y = b' := (congrArg Prod.fst hpair).symm
        subst y
        exact ⟨Mem.fresh_block_alloc m _ _ ma b ha,
          Mem.fresh_block_alloc m' _ _ ma' b' ha'⟩

/-- `Events.extcall_malloc_ok`: malloc satisfies the complete external-call
    contract. -/
theorem extcall_malloc_ok :
    ExtcallProperties ExtcallMallocSem extcall_malloc_signature := by
  refine {
    ec_well_typed := fun _ _ _ _ _ _ h => extcall_malloc_sem_well_typed h
    ec_symbols_preserved := fun _ _ _ _ _ _ _ heq h =>
      extcall_malloc_sem_preserved heq h
    ec_valid_block := fun _ _ _ _ _ _ _ h hv =>
      extcall_malloc_valid_block h hv
    ec_max_perm := fun _ _ _ _ _ _ _ _ _ h hv hp =>
      extcall_malloc_max_perm h hv hp
    ec_readonly := fun _ _ _ _ _ _ _ _ _ _ h hv hl hnw =>
      extcall_malloc_readonly h hv hl hnw
    ec_mem_extends := fun _ _ _ _ _ _ _ _ h hext hargs =>
      extcall_malloc_extends h hext hargs
    ec_mem_inject := fun _ _ _ _ _ _ _ _ _ _ hsym h hinj hargs =>
      extcall_malloc_inject hsym h hinj hargs
    ec_trace_length := fun _ _ _ _ _ _ h => extcall_malloc_sem_trace_length h
    ec_receptive := fun _ _ _ _ _ _ _ h hm =>
      extcall_malloc_sem_receptive h hm
    ec_determ := fun _ _ _ _ _ _ _ _ _ h₁ h₂ =>
      extcall_malloc_determ h₁ h₂ }

/-! ## Dynamic deallocation -/

inductive ExtcallFreeSem (_ge : Senv.T) :
    List Val → Mem → Trace → Val → Mem → Prop where
  | ptr (b : Block) (lo sz : Ptrofs) (m m' : Mem)
      (hl : Mem.load Mptr m b (POfs.unsigned lo - size_chunk Mptr) =
        some (Vptrofs sz))
      (hf : Mem.free m b (POfs.unsigned lo - size_chunk Mptr)
        (POfs.unsigned lo + POfs.unsigned sz) = some m') :
      ExtcallFreeSem _ge [.Vptr b lo] m E0 Vundef m'
  | null (m : Mem) : ExtcallFreeSem _ge [Vnullptr] m E0 Vundef m

def extcall_free_signature : Signature :=
  ⟨[.Xptr], .Xvoid, cc_default⟩

theorem extcall_free_sem_well_typed {ge args m t v m'}
    (h : ExtcallFreeSem ge args m t v m') :
    Val.has_rettype v extcall_free_signature.sig_res := by
  cases h <;> trivial

theorem extcall_free_sem_preserved {ge₁ ge₂ args m t v m'}
    (_ : Senv.equiv ge₁ ge₂) (h : ExtcallFreeSem ge₁ args m t v m') :
    ExtcallFreeSem ge₂ args m t v m' := by
  cases h <;> constructor <;> assumption

theorem extcall_free_sem_trace_length {ge args m t v m'}
    (h : ExtcallFreeSem ge args m t v m') : t.length ≤ 1 := by
  cases h <;> simp [E0]

theorem extcall_free_sem_receptive {ge args m t₁ v m' t₂}
    (h : ExtcallFreeSem ge args m t₁ v m')
    (hm : MatchTraces ge t₁ t₂) :
    ∃ v' m'', ExtcallFreeSem ge args m t₂ v' m'' := by
  cases h <;> cases hm
  · exact ⟨Vundef, m', by constructor <;> assumption⟩
  · exact ⟨Vundef, m, .null m⟩

theorem extcall_free_valid_block {ge args m t v m' b}
    (h : ExtcallFreeSem ge args m t v m')
    (hv : Mem.valid_block m b) : Mem.valid_block m' b := by
  cases h
  · exact Mem.valid_block_free_1 _ _ _ _ _ (by assumption) _ hv
  · exact hv

theorem extcall_free_max_perm {ge args m t v m' b ofs p}
    (h : ExtcallFreeSem ge args m t v m')
    (_ : Mem.valid_block m b) (hp : Mem.perm m' b ofs .Max p) :
    Mem.perm m b ofs .Max p := by
  cases h
  · exact Mem.perm_free_3 _ _ _ _ _ (by assumption) _ _ _ _ hp
  · exact hp

theorem extcall_free_readonly {ge args m t v m' b ofs n bytes}
    (h : ExtcallFreeSem ge args m t v m') (hv : Mem.valid_block m b)
    (hl : Mem.loadbytes m' b ofs n = some bytes)
    (hnw : ∀ i, ofs ≤ i ∧ i < ofs + n → ¬Mem.perm m b i .Max .Writable) :
    Mem.loadbytes m b ofs n = some bytes := by
  cases h
  · rename_i bf lo sz hload hfree
    apply unchanged_on_readonly (Mem.free_unchanged_on (loc_not_writable m) hfree ?_) hv hl hnw
    intro i hi₁ hi₂ hnw'
    apply hnw'
    exact Mem.perm_implies m bf i .Max .Freeable .Writable
      (Mem.perm_cur_max m bf i .Freeable
        (Mem.free_range_perm m bf _ _ m' hfree i ⟨hi₁, hi₂⟩))
      (.perm_F_any _)
  · exact hl

/-- `Events.extcall_free_ok` determinism obligation. -/
theorem extcall_free_determ {ge args m t₁ v₁ m₁ t₂ v₂ m₂}
    (h₁ : ExtcallFreeSem ge args m t₁ v₁ m₁)
    (h₂ : ExtcallFreeSem ge args m t₂ v₂ m₂) :
    MatchTraces ge t₁ t₂ ∧ (t₁ = t₂ → v₁ = v₂ ∧ m₁ = m₂) := by
  cases h₁ <;> cases h₂
  · rename_i b lo sz₁ hl₁ hf₁ sz₂ hl₂ hf₂
    have harg : Vptrofs sz₁ = Vptrofs sz₂ :=
      Option.some.inj (hl₁.symm.trans hl₂)
    have hsz : sz₁ = sz₂ := by
      simpa [Vptrofs, Archi.ptr64, POfs.to_int64_eq] using harg
    subst sz₂
    have hm : m₁ = m₂ := Option.some.inj (hf₁.symm.trans hf₂)
    exact ⟨.match_traces_E0, fun _ => ⟨rfl, hm⟩⟩
  · exact ⟨.match_traces_E0, fun _ => ⟨rfl, rfl⟩⟩

/-- `Events.extcall_free_ok` memory-extension obligation. -/
theorem extcall_free_extends {ge args m t v m₂ m' args'}
    (h : ExtcallFreeSem ge args m t v m₂)
    (hext : Mem.«extends» m m') (hargs : Val.lessdef_list args args') :
    ∃ v' m₂', ExtcallFreeSem ge args' m' t v' m₂' ∧
      Val.lessdef v v' ∧ Mem.«extends» m₂ m₂' ∧
      Mem.unchanged_on (loc_out_of_bounds m) m' m₂' := by
  cases h with
  | ptr b lo sz m m₂ hload hfree =>
    cases hargs with
    | lessdef_list_cons hv hnil =>
      cases hnil with
      | lessdef_list_nil =>
        cases hv with
        | lessdef_refl _ =>
          obtain ⟨v', hload', hv'⟩ := Mem.load_extends hext hload
          cases hv' with
          | lessdef_refl _ =>
            obtain ⟨m₂', hfree', hext'⟩ :=
              Mem.free_parallel_extends hext hfree
            refine ⟨Vundef, m₂', .ptr b lo sz m' m₂' hload' hfree',
              .lessdef_refl _, hext', ?_⟩
            apply Mem.free_unchanged_on (loc_out_of_bounds m) hfree'
            intro i hi₁ hi₂ hout
            apply hout
            exact Mem.perm_implies m b i .Max .Freeable .Nonempty
              (Mem.perm_cur_max m b i .Freeable
                (Mem.free_range_perm m b _ _ m₂ hfree i ⟨hi₁, hi₂⟩))
              (.perm_any_N _)
  | null m =>
    cases hargs with
    | lessdef_list_cons hv hnil =>
      cases hnil with
      | lessdef_list_nil =>
        cases hv with
        | lessdef_refl _ =>
          exact ⟨Vundef, m', .null m', .lessdef_refl _, hext,
            Mem.unchanged_on_refl _ _⟩

/-- `Events.extcall_free_ok` memory-injection obligation. -/
theorem extcall_free_inject {f : Meminj} {ge₁ ge₂ args m t v m₂ m' args'}
    (_hsym : symbols_inject f ge₁ ge₂)
    (h : ExtcallFreeSem ge₁ args m t v m₂)
    (hinj : Mem.inject f m m') (hargs : Val.inject_list f args args') :
    ∃ f' v' m₂', ExtcallFreeSem ge₂ args' m' t v' m₂' ∧
      Val.inject f' v v' ∧ Mem.inject f' m₂ m₂' ∧
      Mem.unchanged_on (loc_unmapped f) m m₂ ∧
      Mem.unchanged_on (loc_out_of_reach f m) m' m₂' ∧
      inject_incr f f' ∧ inject_separated f f' m m' := by
  cases h with
  | ptr b lo sz m m₂ hload hfree =>
    cases hargs with
    | inject_list_cons hv hnil =>
      cases hnil with
      | inject_list_nil =>
        cases hv with
        | inject_ptr _ _ b' lo' delta hfb heq =>
          obtain ⟨v', hload', hvload⟩ := Mem.load_inject hinj hload hfb
          cases hvload with
          | inject_long _ =>
            have hr := Mem.free_range_perm m b _ _ m₂ hfree
            have hpPrev : Mem.perm m b (POfs.unsigned lo - 1) .Max .Nonempty := by
              have hva := Mem.load_valid_access m Mptr b
                (POfs.unsigned lo - size_chunk Mptr) (Vptrofs sz) hload
              apply Mem.perm_cur_max
              apply Mem.perm_implies m b _ .Cur .Readable .Nonempty
              · apply hva.1
                have := size_chunk_pos Mptr
                omega
              · exact .perm_any_N _
            obtain ⟨_, hlo, hhi⟩ :=
              hinj.mi_representable b b' delta lo hfb (Or.inr hpPrev)
            have hadd : POfs.unsigned lo' = POfs.unsigned lo + delta := by
              rw [heq]
              have hrepr : POfs.unsigned (POfs.add lo (POfs.repr delta)) =
                  POfs.unsigned lo + delta := by
                have hadd' : I64.add lo (I64.repr delta) =
                    I64.repr (I64.unsigned lo + delta) := by
                  simp [I64.add, I64.repr, I64.unsigned, BitVec.ofInt_add,
                    BitVec.ofNat_toNat]
                unfold POfs.add POfs.repr POfs.unsigned
                rw [hadd', I64.unsigned_repr]
                · exact hlo
                · exact hhi
              exact hrepr
            obtain ⟨m₂', hfree', hinj'⟩ :=
              Mem.free_parallel_inject hinj hfree hfb
            have hload'' : Mem.load Mptr m' b'
                (POfs.unsigned lo' - size_chunk Mptr) = some (Vptrofs sz) := by
              rw [hadd]
              have hoff : POfs.unsigned lo + delta - size_chunk Mptr =
                  POfs.unsigned lo - size_chunk Mptr + delta := by omega
              rw [hoff]
              exact hload'
            have hfree'' : Mem.free m' b'
                (POfs.unsigned lo' - size_chunk Mptr)
                (POfs.unsigned lo' + POfs.unsigned sz) = some m₂' := by
              rw [hadd]
              have hloff : POfs.unsigned lo + delta - size_chunk Mptr =
                  POfs.unsigned lo - size_chunk Mptr + delta := by omega
              have hhioff : POfs.unsigned lo + delta + POfs.unsigned sz =
                  POfs.unsigned lo + POfs.unsigned sz + delta := by omega
              rw [hloff, hhioff]
              exact hfree'
            refine ⟨f, Vundef, m₂', .ptr b' lo' sz m' m₂' hload'' hfree'',
              .val_inject_undef _, hinj', ?_, ?_, inject_incr_refl f, ?_⟩
            · apply Mem.free_unchanged_on (loc_unmapped f) hfree
              intro _ _ _ hunmapped
              unfold loc_unmapped at hunmapped
              rw [hfb] at hunmapped
              contradiction
            · apply Mem.free_unchanged_on (loc_out_of_reach f m) hfree''
              intro i hi₁ hi₂ hout
              apply hout b delta hfb
              apply Mem.perm_cur_max
              apply Mem.perm_implies m b (i - delta) .Cur .Freeable .Nonempty
              · apply hr
                rw [hadd] at hi₁ hi₂
                omega
              · exact .perm_F_any _
            · intro x y d hold hnew
              rw [hold] at hnew
              contradiction
  | null m =>
    cases hargs with
    | inject_list_cons hv hnil =>
      cases hnil with
      | inject_list_nil =>
        simp [Vnullptr, Archi.ptr64] at hv
        cases hv
        refine ⟨f, Vundef, m', ?_, .val_inject_undef _, hinj,
          Mem.unchanged_on_refl _ _, Mem.unchanged_on_refl _ _,
          inject_incr_refl f, ?_⟩
        · simpa [Vnullptr, Archi.ptr64] using
            (ExtcallFreeSem.null (_ge := ge₂) m')
        · intro _ _ _ hnone hsome
          rw [hnone] at hsome
          contradiction

/-- `Events.extcall_free_ok`: dynamic deallocation satisfies the complete
    external-call contract. -/
theorem extcall_free_ok :
    ExtcallProperties ExtcallFreeSem extcall_free_signature := by
  refine {
    ec_well_typed := fun _ _ _ _ _ _ h => extcall_free_sem_well_typed h
    ec_symbols_preserved := fun _ _ _ _ _ _ _ heq h =>
      extcall_free_sem_preserved heq h
    ec_valid_block := fun _ _ _ _ _ _ _ h hv => extcall_free_valid_block h hv
    ec_max_perm := fun _ _ _ _ _ _ _ _ _ h hv hp =>
      extcall_free_max_perm h hv hp
    ec_readonly := fun _ _ _ _ _ _ _ _ _ _ h hv hl hnw =>
      extcall_free_readonly h hv hl hnw
    ec_mem_extends := fun _ _ _ _ _ _ _ _ h hext hargs =>
      extcall_free_extends h hext hargs
    ec_mem_inject := fun _ _ _ _ _ _ _ _ _ _ hsym h hinj hargs =>
      extcall_free_inject hsym h hinj hargs
    ec_trace_length := fun _ _ _ _ _ _ h => extcall_free_sem_trace_length h
    ec_receptive := fun _ _ _ _ _ _ _ h hm => extcall_free_sem_receptive h hm
    ec_determ := fun _ _ _ _ _ _ _ _ _ h₁ h₂ => extcall_free_determ h₁ h₂ }

/-! ## Block copy -/

/-- `Events.extcall_memcpy_sem`: semantics of a fixed-size, fixed-alignment
    memory copy. -/
inductive ExtcallMemcpySem (sz al : Int) (_ge : Senv.T) :
    List Val → Mem → Trace → Val → Mem → Prop where
  | intro (bdst : Block) (odst : Ptrofs) (bsrc : Block) (osrc : Ptrofs)
      (m : Mem) (bytes : List Memval) (m' : Mem)
      (hal : al = 1 ∨ al = 2 ∨ al = 4 ∨ al = 8)
      (hsz : 0 ≤ sz) (halSz : al ∣ sz)
      (hsrcAl : 0 < sz → al ∣ POfs.unsigned osrc)
      (hdstAl : 0 < sz → al ∣ POfs.unsigned odst)
      (hsep : bsrc ≠ bdst ∨ POfs.unsigned osrc = POfs.unsigned odst ∨
        POfs.unsigned osrc + sz ≤ POfs.unsigned odst ∨
        POfs.unsigned odst + sz ≤ POfs.unsigned osrc)
      (hl : Mem.loadbytes m bsrc (POfs.unsigned osrc) sz = some bytes)
      (hs : Mem.storebytes m bdst (POfs.unsigned odst) bytes = some m') :
      ExtcallMemcpySem sz al _ge [.Vptr bdst odst, .Vptr bsrc osrc]
        m E0 Vundef m'

def extcall_memcpy_signature : Signature :=
  ⟨[.Xptr, .Xptr], .Xvoid, cc_default⟩

theorem extcall_memcpy_sem_well_typed {sz al ge args m t v m'}
    (h : ExtcallMemcpySem sz al ge args m t v m') :
    Val.has_rettype v extcall_memcpy_signature.sig_res := by
  cases h
  trivial

theorem extcall_memcpy_sem_preserved {sz al ge₁ ge₂ args m t v m'}
    (_ : Senv.equiv ge₁ ge₂) (h : ExtcallMemcpySem sz al ge₁ args m t v m') :
    ExtcallMemcpySem sz al ge₂ args m t v m' := by
  cases h
  constructor <;> assumption

theorem extcall_memcpy_sem_trace_length {sz al ge args m t v m'}
    (h : ExtcallMemcpySem sz al ge args m t v m') : t.length ≤ 1 := by
  cases h
  simp [E0]

theorem extcall_memcpy_sem_receptive {sz al ge args m t₁ v m' t₂}
    (h : ExtcallMemcpySem sz al ge args m t₁ v m')
    (hm : MatchTraces ge t₁ t₂) :
    ∃ v' m'', ExtcallMemcpySem sz al ge args m t₂ v' m'' := by
  cases h
  cases hm
  exact ⟨Vundef, m', by constructor <;> assumption⟩

theorem extcall_memcpy_valid_block {sz al ge args m t v m' b}
    (h : ExtcallMemcpySem sz al ge args m t v m')
    (hv : Mem.valid_block m b) : Mem.valid_block m' b := by
  cases h
  exact Mem.storebytes_valid_block_1 _ _ _ _ _ (by assumption) b hv

theorem extcall_memcpy_max_perm {sz al ge args m t v m' b ofs p}
    (h : ExtcallMemcpySem sz al ge args m t v m')
    (_ : Mem.valid_block m b) (hp : Mem.perm m' b ofs .Max p) :
    Mem.perm m b ofs .Max p := by
  cases h
  exact Mem.perm_storebytes_2 _ _ _ _ _ (by assumption) b ofs .Max p hp

theorem extcall_memcpy_readonly {sz al ge args m t v m' b ofs n bytes}
    (h : ExtcallMemcpySem sz al ge args m t v m')
    (hv : Mem.valid_block m b) (hl : Mem.loadbytes m' b ofs n = some bytes)
    (hnw : ∀ i, ofs ≤ i ∧ i < ofs + n → ¬Mem.perm m b i .Max .Writable) :
    Mem.loadbytes m b ofs n = some bytes := by
  cases h
  apply unchanged_on_readonly
    (Mem.storebytes_unchanged_on (loc_not_writable m) (by assumption) ?_) hv hl hnw
  intro i hi₁ hi₂ hnw'
  apply hnw'
  exact Mem.perm_cur_max m _ i .Writable
    (Mem.storebytes_range_perm m _ _ _ _ (by assumption) i
      (by simpa using And.intro hi₁ hi₂))

/-- `Events.extcall_memcpy_ok` memory-extension obligation. -/
theorem extcall_memcpy_extends {sz al ge args m t v m₂ m' args'}
    (h : ExtcallMemcpySem sz al ge args m t v m₂)
    (hext : Mem.«extends» m m') (hargs : Val.lessdef_list args args') :
    ∃ v' m₂', ExtcallMemcpySem sz al ge args' m' t v' m₂' ∧
      Val.lessdef v v' ∧ Mem.«extends» m₂ m₂' ∧
      Mem.unchanged_on (loc_out_of_bounds m) m' m₂' := by
  cases h with
  | intro bdst odst bsrc osrc m bytes m₂ hal hsz halSz hsrcAl hdstAl hsep hl hs =>
    cases hargs with
    | lessdef_list_cons hdst htail =>
      cases htail with
      | lessdef_list_cons hsrc hnil =>
        cases hnil with
        | lessdef_list_nil =>
          cases hdst with
          | lessdef_refl _ =>
            cases hsrc with
            | lessdef_refl _ =>
              obtain ⟨bytes', hl', hbytes⟩ := Mem.loadbytes_extends hext hl
              obtain ⟨m₂', hs', hext'⟩ :=
                Mem.storebytes_within_extends hext hs hbytes
              refine ⟨Vundef, m₂', ?_, .lessdef_refl _, hext', ?_⟩
              · exact .intro bdst odst bsrc osrc m' bytes' m₂' hal hsz halSz
                  hsrcAl hdstAl hsep hl' hs'
              · apply Mem.storebytes_unchanged_on (loc_out_of_bounds m) hs'
                intro i hi₁ hi₂ hout
                apply hout
                apply Mem.perm_implies m bdst i .Max .Writable .Nonempty
                · apply Mem.perm_cur_max
                  apply Mem.storebytes_range_perm m bdst (POfs.unsigned odst)
                    bytes m₂ hs i
                  exact ⟨hi₁, by simpa [hbytes.length_eq] using hi₂⟩
                · exact .perm_any_N _

/-- `Events.extcall_memcpy_ok` memory-injection obligation. -/
theorem extcall_memcpy_inject {f : Meminj}
    {sz al : Int} {ge₁ ge₂ : Senv.T} {args : List Val} {m : Mem}
    {t : Trace} {v : Val} {m₂ m' : Mem} {args' : List Val}
    (_hsym : symbols_inject f ge₁ ge₂)
    (h : ExtcallMemcpySem sz al ge₁ args m t v m₂)
    (hinj : Mem.inject f m m') (hargs : Val.inject_list f args args') :
    ∃ f' v' m₂', ExtcallMemcpySem sz al ge₂ args' m' t v' m₂' ∧
      Val.inject f' v v' ∧ Mem.inject f' m₂ m₂' ∧
      Mem.unchanged_on (loc_unmapped f) m m₂ ∧
      Mem.unchanged_on (loc_out_of_reach f m) m' m₂' ∧
      inject_incr f f' ∧ inject_separated f f' m m' := by
  cases h with
  | intro bdst odst bsrc osrc m bytes m₂ hal hsz halSz hsrcAl hdstAl hsep hl hs =>
    cases hargs with
    | inject_list_cons hdst htail =>
      cases htail with
      | inject_list_cons hsrc hnil =>
        cases hnil with
        | inject_list_nil =>
          cases hdst with
          | inject_ptr _ _ bdst' odst' deltaDst hfdst hdstEq =>
            cases hsrc with
            | inject_ptr _ _ bsrc' osrc' deltaSrc hfsrc hsrcEq =>
              by_cases hz : sz = 0
              · have hlEmpty := Mem.loadbytes_empty m bsrc
                    (POfs.unsigned osrc) sz (by omega)
                have hbytes : bytes = [] := Option.some.inj (hl.symm.trans hlEmpty)
                subst bytes
                obtain ⟨m₂', hs'⟩ := Mem.range_perm_storebytes m' bdst'
                  (POfs.unsigned odst') [] (by
                    intro i hi
                    simp only [List.length_nil, Int.ofNat_zero, Int.add_zero] at hi
                    omega)
                have hl' : Mem.loadbytes m' bsrc' (POfs.unsigned osrc') sz = some [] :=
                  Mem.loadbytes_empty m' bsrc' (POfs.unsigned osrc') sz (by omega)
                refine ⟨f, Vundef, m₂', ?_, .val_inject_undef _,
                  Mem.storebytes_empty_inject hinj hs hs', ?_, ?_,
                  inject_incr_refl f, ?_⟩
                · exact .intro bdst' odst' bsrc' osrc' m' [] m₂' hal hsz halSz
                    (fun hpos => by omega) (fun hpos => by omega) (by omega) hl' hs'
                · apply Mem.storebytes_unchanged_on (loc_unmapped f) hs
                  intro i hi₁ hi₂
                  simp only [List.length_nil, Int.ofNat_zero, Int.add_zero] at hi₂
                  omega
                · apply Mem.storebytes_unchanged_on (loc_out_of_reach f m) hs'
                  intro i hi₁ hi₂
                  simp only [List.length_nil, Int.ofNat_zero, Int.add_zero] at hi₂
                  omega
                · intro x y d hold hnew
                  rw [hold] at hnew
                  contradiction
              · have hpos : 0 < sz := by omega
                have hlen : (bytes.length : Int) = sz := by
                  rw [Mem.loadbytes_length m bsrc (POfs.unsigned osrc) sz bytes hl,
                    Int.toNat_of_nonneg hsz]
                have hrSrc : Mem.range_perm m bsrc (POfs.unsigned osrc)
                    (POfs.unsigned osrc + sz) .Cur .Nonempty :=
                  Mem.range_perm_implies m bsrc (POfs.unsigned osrc)
                    (POfs.unsigned osrc + sz) .Cur .Readable .Nonempty
                    (Mem.loadbytes_range_perm m bsrc (POfs.unsigned osrc) sz bytes hl)
                    (.perm_any_N _)
                have hrDst : Mem.range_perm m bdst (POfs.unsigned odst)
                    (POfs.unsigned odst + sz) .Cur .Nonempty := by
                  apply Mem.range_perm_implies m bdst (POfs.unsigned odst)
                    (POfs.unsigned odst + sz) .Cur .Writable .Nonempty
                  · simpa [hlen] using
                      (Mem.storebytes_range_perm m bdst (POfs.unsigned odst)
                        bytes m₂ hs)
                  · exact .perm_any_N _
                have hpSrc : Mem.perm m bsrc (POfs.unsigned osrc) .Cur .Nonempty :=
                  hrSrc _ (by omega)
                have hpDst : Mem.perm m bdst (POfs.unsigned odst) .Cur .Nonempty :=
                  hrDst _ (by omega)
                have hsrcAddr : POfs.unsigned osrc' =
                    POfs.unsigned osrc + deltaSrc := by
                  rw [hsrcEq]
                  exact Mem.address_inject hinj hpSrc hfsrc
                have hdstAddr : POfs.unsigned odst' =
                    POfs.unsigned odst + deltaDst := by
                  rw [hdstEq]
                  exact Mem.address_inject hinj hpDst hfdst
                obtain ⟨bytes', hlMapped, hbytes⟩ :=
                  Mem.loadbytes_inject hinj hl hfsrc
                have hl' : Mem.loadbytes m' bsrc' (POfs.unsigned osrc') sz =
                    some bytes' := by
                  rw [hsrcAddr]
                  exact hlMapped
                obtain ⟨m₂', hsMapped, hinj'⟩ :=
                  Mem.storebytes_mapped_inject hinj hs hfdst hbytes
                have hs' : Mem.storebytes m' bdst' (POfs.unsigned odst') bytes' =
                    some m₂' := by
                  rw [hdstAddr]
                  exact hsMapped
                have hsrcAl' : al ∣ POfs.unsigned osrc' := by
                  rw [hsrcAddr]
                  exact Mem.aligned_area_inject hinj hal hpos halSz
                    hrSrc (hsrcAl hpos) hfsrc
                have hdstAl' : al ∣ POfs.unsigned odst' := by
                  rw [hdstAddr]
                  exact Mem.aligned_area_inject hinj hal hpos halSz
                    hrDst (hdstAl hpos) hfdst
                have hsep' : bsrc' ≠ bdst' ∨
                    POfs.unsigned osrc' = POfs.unsigned odst' ∨
                    POfs.unsigned osrc' + sz ≤ POfs.unsigned odst' ∨
                    POfs.unsigned odst' + sz ≤ POfs.unsigned osrc' := by
                  rw [hsrcAddr, hdstAddr]
                  exact Mem.disjoint_or_equal_inject hinj hfsrc hfdst
                    (Mem.range_perm_max m bsrc (POfs.unsigned osrc)
                      (POfs.unsigned osrc + sz) .Cur .Nonempty hrSrc)
                    (Mem.range_perm_max m bdst (POfs.unsigned odst)
                      (POfs.unsigned odst + sz) .Cur .Nonempty hrDst)
                    hpos hsep
                refine ⟨f, Vundef, m₂',
                  .intro bdst' odst' bsrc' osrc' m' bytes' m₂' hal hsz halSz
                    (fun _ => hsrcAl') (fun _ => hdstAl') hsep' hl' hs',
                  .val_inject_undef _, hinj', ?_, ?_, inject_incr_refl f, ?_⟩
                · apply Mem.storebytes_unchanged_on (loc_unmapped f) hs
                  intro _ _ _ hunmapped
                  unfold loc_unmapped at hunmapped
                  rw [hfdst] at hunmapped
                  contradiction
                · apply Mem.storebytes_unchanged_on (loc_out_of_reach f m) hs'
                  intro i hi₁ hi₂ hout
                  apply hout bdst deltaDst hfdst
                  apply Mem.perm_cur_max
                  apply Mem.perm_implies m bdst (i - deltaDst)
                    .Cur .Writable .Nonempty
                  · apply Mem.storebytes_range_perm m bdst (POfs.unsigned odst)
                      bytes m₂ hs
                    constructor
                    · rw [hdstAddr] at hi₁
                      omega
                    · rw [hdstAddr] at hi₂
                      rw [← hbytes.length_eq] at hi₂
                      omega
                  · exact .perm_any_N _
                · intro x y d hold hnew
                  rw [hold] at hnew
                  contradiction

theorem extcall_memcpy_determ {sz al ge args m t₁ v₁ m₁ t₂ v₂ m₂}
    (h₁ : ExtcallMemcpySem sz al ge args m t₁ v₁ m₁)
    (h₂ : ExtcallMemcpySem sz al ge args m t₂ v₂ m₂) :
    MatchTraces ge t₁ t₂ ∧ (t₁ = t₂ → v₁ = v₂ ∧ m₁ = m₂) := by
  cases h₁
  cases h₂
  rename_i bdst odst bsrc osrc bytes₁ _ _ _ _ _ _ hl₁ hs₁
    bytes₂ _ _ _ _ _ _ hl₂ hs₂
  have hbytes : bytes₁ = bytes₂ := Option.some.inj (hl₁.symm.trans hl₂)
  subst bytes₂
  have hm : m₁ = m₂ := Option.some.inj (hs₁.symm.trans hs₂)
  exact ⟨.match_traces_E0, fun _ => ⟨rfl, hm⟩⟩

/-- `Events.extcall_memcpy_ok`: fixed-size block copying satisfies the
    complete external-call contract. -/
theorem extcall_memcpy_ok (sz al : Int) :
    ExtcallProperties (ExtcallMemcpySem sz al) extcall_memcpy_signature := by
  refine {
    ec_well_typed := fun _ _ _ _ _ _ h => extcall_memcpy_sem_well_typed h
    ec_symbols_preserved := fun _ _ _ _ _ _ _ heq h =>
      extcall_memcpy_sem_preserved heq h
    ec_valid_block := fun _ _ _ _ _ _ _ h hv => extcall_memcpy_valid_block h hv
    ec_max_perm := fun _ _ _ _ _ _ _ _ _ h hv hp =>
      extcall_memcpy_max_perm h hv hp
    ec_readonly := fun _ _ _ _ _ _ _ _ _ _ h hv hl hnw =>
      extcall_memcpy_readonly h hv hl hnw
    ec_mem_extends := fun _ _ _ _ _ _ _ _ h hext hargs =>
      extcall_memcpy_extends h hext hargs
    ec_mem_inject := fun _ _ _ _ _ _ _ _ _ _ hsym h hinj hargs =>
      extcall_memcpy_inject hsym h hinj hargs
    ec_trace_length := fun _ _ _ _ _ _ h => extcall_memcpy_sem_trace_length h
    ec_receptive := fun _ _ _ _ _ _ _ h hm =>
      extcall_memcpy_sem_receptive h hm
    ec_determ := fun _ _ _ _ _ _ _ _ _ h₁ h₂ => extcall_memcpy_determ h₁ h₂ }

/-! ## Annotations -/

/-- `Events.extcall_annot_sem`: an annotation emits its text and the external
    representations of its arguments without changing memory. -/
inductive ExtcallAnnotSem (text : String) (targs : List Typ) (ge : Senv.T) :
    List Val → Mem → Trace → Val → Mem → Prop where
  | intro (vargs : List Val) (m : Mem) (args : List Eventval)
      (hmatch : EventvalListMatch ge args targs vargs) :
      ExtcallAnnotSem text targs ge vargs m [.Event_annot text args] Vundef m

def extcall_annot_signature (targs : List Typ) : Signature :=
  ⟨targs.map inj_type, .Xvoid, cc_default⟩

/-- `Events.extcall_annot_ok`: annotation calls satisfy the complete
    external-call contract. -/
theorem extcall_annot_ok (text : String) (targs : List Typ) :
    ExtcallProperties (ExtcallAnnotSem text targs)
      (extcall_annot_signature targs) := by
  refine {
    ec_well_typed := ?_
    ec_symbols_preserved := ?_
    ec_valid_block := ?_
    ec_max_perm := ?_
    ec_readonly := ?_
    ec_mem_extends := ?_
    ec_mem_inject := ?_
    ec_trace_length := ?_
    ec_receptive := ?_
    ec_determ := ?_ }
  · intro _ _ _ _ _ _ h
    cases h
    trivial
  · intro ge₁ ge₂ vargs m _ _ _ heq h
    cases h with
    | intro args hmatch =>
      exact .intro vargs m args
        (eventval_list_match_preserved heq.2.1 heq.1 hmatch)
  · intro _ _ _ _ _ _ _ h hv
    cases h
    exact hv
  · intro _ _ _ _ _ _ _ _ _ h _ hp
    cases h
    exact hp
  · intro _ _ _ _ _ _ _ _ _ _ h _ hl _
    cases h
    exact hl
  · intro _ _ _ _ _ _ m' vargs' h hext hargs
    cases h with
    | intro args hmatch =>
      exact ⟨Vundef, m',
        .intro vargs' m' args (eventval_list_match_lessdef hmatch hargs),
        .lessdef_refl _, hext, Mem.unchanged_on_refl _ _⟩
  · intro ge₁ ge₂ _ _ _ _ _ f m' vargs' hsym h hinj hargs
    cases h with
    | intro args hmatch =>
      refine ⟨f, Vundef, m',
        .intro vargs' m' args (eventval_list_match_inject hsym hmatch hargs),
        .val_inject_undef _, hinj, Mem.unchanged_on_refl _ _,
        Mem.unchanged_on_refl _ _, inject_incr_refl f, ?_⟩
      intro b₁ b₂ delta hnone hsome
      rw [hnone] at hsome
      contradiction
  · intro _ _ _ _ _ _ h
    cases h
    simp
  · intro _ _ _ t₁ vres₁ m₁ t₂ h hm
    have hout : output_trace t₁ := by
      cases h
      simp [output_trace, output_event]
    have ht : t₁ = t₂ := match_traces_output_determ hm hout
    subst t₂
    exact ⟨vres₁, m₁, h⟩
  · intro _ _ _ _ _ _ _ _ _ h₁ h₂
    cases h₁ with
    | intro args₁ hm₁ =>
      cases h₂ with
      | intro args₂ hm₂ =>
        have hargs : args₁ = args₂ :=
          eventval_list_match_determ_2 hm₁ hm₂
        subst args₂
        exact ⟨.match_traces_annot text args₁, fun _ => ⟨rfl, rfl⟩⟩

/-- `Events.extcall_annot_val_sem`: a single-value annotation emits the
    external representation of its argument and returns that argument. -/
inductive ExtcallAnnotValSem (text : String) (targ : Typ) (ge : Senv.T) :
    List Val → Mem → Trace → Val → Mem → Prop where
  | intro (varg : Val) (m : Mem) (arg : Eventval)
      (hmatch : EventvalMatch ge arg targ varg) :
      ExtcallAnnotValSem text targ ge [varg] m
        [.Event_annot text [arg]] varg m

def extcall_annot_val_signature (targ : Typ) : Signature :=
  ⟨[inj_type targ], inj_type targ, cc_default⟩

/-- `Events.extcall_annot_val_ok`: value-returning annotations satisfy the
    complete external-call contract. -/
theorem extcall_annot_val_ok (text : String) (targ : Typ) :
    ExtcallProperties (ExtcallAnnotValSem text targ)
      (extcall_annot_val_signature targ) := by
  refine {
    ec_well_typed := ?_
    ec_symbols_preserved := ?_
    ec_valid_block := ?_
    ec_max_perm := ?_
    ec_readonly := ?_
    ec_mem_extends := ?_
    ec_mem_inject := ?_
    ec_trace_length := ?_
    ec_receptive := ?_
    ec_determ := ?_ }
  · intro _ _ _ _ _ _ h
    cases h
    rename_i arg hmatch
    exact Val.has_inj_type _ _ (eventval_match_type hmatch)
  · intro ge₁ ge₂ _ m _ vres _ heq h
    cases h
    rename_i arg hmatch
    exact .intro vres m arg
      (eventval_match_preserved heq.2.1 heq.1 hmatch)
  · intro _ _ _ _ _ _ _ h hv
    cases h
    exact hv
  · intro _ _ _ _ _ _ _ _ _ h _ hp
    cases h
    exact hp
  · intro _ _ _ _ _ _ _ _ _ _ h _ hl _
    cases h
    exact hl
  · intro _ _ _ _ vres _ m' vargs' h hext hargs
    cases h
    rename_i arg hmatch
    obtain ⟨varg', hvargs, hv⟩ :
        ∃ varg', vargs' = [varg'] ∧ Val.lessdef vres varg' := by
      cases hargs with
      | lessdef_list_cons hv htail =>
        cases htail with
        | lessdef_list_nil => exact ⟨_, rfl, hv⟩
    subst vargs'
    exact ⟨varg', m',
      .intro varg' m' arg (eventval_match_lessdef hmatch hv),
      hv, hext, Mem.unchanged_on_refl _ _⟩
  · intro _ _ _ _ _ vres _ f m' vargs' hsym h hinj hargs
    cases h
    rename_i arg hmatch
    obtain ⟨varg', hvargs, hv⟩ :
        ∃ varg', vargs' = [varg'] ∧ Val.inject f vres varg' := by
      cases hargs with
      | inject_list_cons hv htail =>
        cases htail with
        | inject_list_nil => exact ⟨_, rfl, hv⟩
    subst vargs'
    refine ⟨f, varg', m',
      .intro varg' m' arg (eventval_match_inject hsym hmatch hv),
      hv, hinj, Mem.unchanged_on_refl _ _, Mem.unchanged_on_refl _ _,
      inject_incr_refl f, ?_⟩
    intro b₁ b₂ delta hnone hsome
    rw [hnone] at hsome
    contradiction
  · intro _ _ _ _ _ _ h
    cases h
    simp
  · intro _ _ _ t₁ vres₁ m₁ t₂ h hm
    have hout : output_trace t₁ := by
      cases h
      simp [output_trace, output_event]
    have ht : t₁ = t₂ := match_traces_output_determ hm hout
    subst t₂
    exact ⟨vres₁, m₁, h⟩
  · intro _ _ _ _ _ _ _ _ _ h₁ h₂
    cases h₁
    rename_i arg₁ hm₁
    cases h₂
    rename_i arg₂ hm₂
    have harg : arg₁ = arg₂ := eventval_match_determ_2 hm₁ hm₂
    subst arg₂
    exact ⟨.match_traces_annot text [arg₁], fun _ => ⟨rfl, rfl⟩⟩

/-! ## Debug built-ins -/

/-- `Events.extcall_debug_sem`: debug built-ins have no observable or memory
    effect at this semantic level. -/
inductive ExtcallDebugSem (_ge : Senv.T) :
    List Val → Mem → Trace → Val → Mem → Prop where
  | intro (vargs : List Val) (m : Mem) :
      ExtcallDebugSem _ge vargs m E0 Vundef m

def extcall_debug_signature (targs : List Typ) : Signature :=
  ⟨targs.map inj_type, .Xvoid, cc_default⟩

/-- `Events.extcall_debug_ok`: debug built-ins satisfy the complete
    external-call contract. -/
theorem extcall_debug_ok (targs : List Typ) :
    ExtcallProperties ExtcallDebugSem (extcall_debug_signature targs) := by
  refine {
    ec_well_typed := ?_
    ec_symbols_preserved := ?_
    ec_valid_block := ?_
    ec_max_perm := ?_
    ec_readonly := ?_
    ec_mem_extends := ?_
    ec_mem_inject := ?_
    ec_trace_length := ?_
    ec_receptive := ?_
    ec_determ := ?_ }
  · intro _ _ _ _ _ _ h
    cases h
    trivial
  · intro _ _ vargs m _ _ _ _ h
    cases h
    exact .intro vargs m
  · intro _ _ _ _ _ _ _ h hv
    cases h
    exact hv
  · intro _ _ _ _ _ _ _ _ _ h _ hp
    cases h
    exact hp
  · intro _ _ _ _ _ _ _ _ _ _ h _ hl _
    cases h
    exact hl
  · intro _ _ _ _ _ _ m' vargs' h hext _
    cases h
    exact ⟨Vundef, m', .intro vargs' m', .lessdef_refl _, hext,
      Mem.unchanged_on_refl _ _⟩
  · intro _ _ _ _ _ _ _ f m' vargs' _ h hinj _
    cases h
    refine ⟨f, Vundef, m', .intro vargs' m', .val_inject_undef _, hinj,
      Mem.unchanged_on_refl _ _, Mem.unchanged_on_refl _ _,
      inject_incr_refl f, ?_⟩
    intro b₁ b₂ delta hnone hsome
    rw [hnone] at hsome
    contradiction
  · intro _ _ _ _ _ _ h
    cases h
    simp [E0]
  · intro _ _ _ _ _ _ _ h hm
    cases h
    cases hm
    exact ⟨Vundef, _, .intro _ _⟩
  · intro _ _ _ _ _ _ _ _ _ h₁ h₂
    cases h₁
    cases h₂
    exact ⟨.match_traces_E0, fun _ => ⟨rfl, rfl⟩⟩

/-! ## Known built-in functions -/

/-- `Events.known_builtin_sem`: known built-ins are pure partial functions on
    values; they emit no trace and do not access memory. -/
inductive KnownBuiltinSem (bf : builtin_function) (_ge : Senv.T) :
    List Val → Mem → Trace → Val → Mem → Prop where
  | intro (vargs : List Val) (vres : Val) (m : Mem)
      (hsem : builtin_function_sem bf vargs = some vres) :
      KnownBuiltinSem bf _ge vargs m E0 vres m

/-- `Events.known_builtin_sem_inject`. -/
theorem known_builtin_sem_inject {bf : builtin_function} {ge ge' : Senv.T}
    {vargs : List Val} {m₁ : Mem} {t : Trace} {vres : Val} {m₂ : Mem}
    {f : Meminj} {vargs' : List Val} {m' : Mem}
    (h : KnownBuiltinSem bf ge vargs m₁ t vres m₂)
    (hargs : Val.inject_list f vargs vargs') :
    ∃ vres', KnownBuiltinSem bf ge' vargs' m' t vres' m' ∧
      Val.inject f vres vres' := by
  cases h
  rename_i hsem
  obtain ⟨vres', hsem', hv⟩ :=
    builtin_function_sem_inject bf vargs vres f vargs' hsem hargs
  exact ⟨vres', .intro vargs' vres' m' hsem', hv⟩

/-- `Events.known_builtin_sem_lessdef`. -/
theorem known_builtin_sem_lessdef {bf : builtin_function} {ge ge' : Senv.T}
    {vargs : List Val} {m₁ : Mem} {t : Trace} {vres : Val} {m₂ : Mem}
    {vargs' : List Val} {m' : Mem}
    (h : KnownBuiltinSem bf ge vargs m₁ t vres m₂)
    (hargs : Val.lessdef_list vargs vargs') :
    ∃ vres', KnownBuiltinSem bf ge' vargs' m' t vres' m' ∧
      Val.lessdef vres vres' := by
  cases h
  rename_i hsem
  obtain ⟨vres', hsem', hv⟩ :=
    builtin_function_sem_lessdef bf vargs vres vargs' hsem hargs
  exact ⟨vres', .intro vargs' vres' m' hsem', hv⟩

/-- `Events.known_builtin_ok`: every known built-in satisfies the complete
    external-call contract described by its signature. -/
theorem known_builtin_ok (bf : builtin_function) :
    ExtcallProperties (KnownBuiltinSem bf) (builtin_function_sig bf) := by
  refine {
    ec_well_typed := ?_
    ec_symbols_preserved := ?_
    ec_valid_block := ?_
    ec_max_perm := ?_
    ec_readonly := ?_
    ec_mem_extends := ?_
    ec_mem_inject := ?_
    ec_trace_length := ?_
    ec_receptive := ?_
    ec_determ := ?_ }
  · intro _ vargs _ _ _ _ h
    cases h
    rename_i hsem
    have hwt := (builtin_function_sem bf).bs_well_typed vargs
    change val_opt_has_rettype (builtin_function_sem bf vargs)
      (builtin_function_sig bf).sig_res at hwt
    rw [hsem] at hwt
    exact hwt
  · intro _ _ vargs m _ vres _ _ h
    cases h
    rename_i hsem
    exact .intro vargs vres m hsem
  · intro _ _ _ _ _ _ _ h hv
    cases h
    exact hv
  · intro _ _ _ _ _ _ _ _ _ h _ hp
    cases h
    exact hp
  · intro _ _ _ _ _ _ _ _ _ _ h _ hl _
    cases h
    exact hl
  · intro ge vargs m _ vres _ m' vargs' h hext hargs
    cases h
    rename_i hsem
    obtain ⟨vres', hsem', hv⟩ :=
      builtin_function_sem_lessdef bf vargs vres vargs' hsem hargs
    exact ⟨vres', m', .intro vargs' vres' m' hsem', hv, hext,
      Mem.unchanged_on_refl _ _⟩
  · intro _ ge₂ vargs m _ vres _ f m' vargs' _ h hinj hargs
    cases h
    rename_i hsem
    obtain ⟨vres', hsem', hv⟩ :=
      builtin_function_sem_inject bf vargs vres f vargs' hsem hargs
    refine ⟨f, vres', m', .intro vargs' vres' m' hsem', hv, hinj,
      Mem.unchanged_on_refl _ _,
      Mem.unchanged_on_refl _ _, inject_incr_refl f, ?_⟩
    intro b₁ b₂ delta hnone hsome
    rw [hnone] at hsome
    contradiction
  · intro _ _ _ _ _ _ h
    cases h
    simp [E0]
  · intro _ _ _ _ _ _ _ h hm
    cases h
    rename_i hsem
    cases hm
    exact ⟨_, _, .intro _ _ _ hsem⟩
  · intro _ vargs _ _ vres₁ _ _ vres₂ _ h₁ h₂
    cases h₁
    rename_i hsem₁
    cases h₂
    rename_i hsem₂
    have hv : vres₁ = vres₂ := Option.some.inj (hsem₁.symm.trans hsem₂)
    subst vres₂
    exact ⟨.match_traces_E0, fun _ => ⟨rfl, rfl⟩⟩

/-! ## Combined semantics of external calls -/

/-- Constructive replacement for the two abstract semantic parameters in
    CompCert's `Events.v`.  A target supplies semantics for genuinely external
    functions and inline assembly together with the standard external-call
    contract.  Making this dependency explicit avoids global axioms while
    preserving the source semantics' parameterization. -/
class ExternalCalls where
  external_functions_sem : String → Signature → ExtcallSem
  external_functions_properties : ∀ name sg,
    ExtcallProperties (external_functions_sem name sg) sg
  inline_assembly_sem : String → Signature → ExtcallSem
  inline_assembly_properties : ∀ text sg,
    ExtcallProperties (inline_assembly_sem text sg) sg

/-- `Events.builtin_or_external_sem`. -/
def builtin_or_external_sem [calls : ExternalCalls]
    (name : String) (sg : Signature) : ExtcallSem :=
  match lookup_builtin_function name sg with
  | some bf => KnownBuiltinSem bf
  | none => calls.external_functions_sem name sg

/-- `Events.builtin_or_external_sem_ok`. -/
theorem builtin_or_external_sem_ok [calls : ExternalCalls]
    (name : String) (sg : Signature) :
    ExtcallProperties (builtin_or_external_sem name sg) sg := by
  unfold builtin_or_external_sem
  split
  case h_1 bf hlookup =>
    have hsig := lookup_builtin_function_sig name sg bf hlookup
    simpa [hsig] using known_builtin_ok bf
  case h_2 => exact calls.external_functions_properties name sg

/-- `Events.external_call`: dispatch an `ExternalFunction` to its semantic
    relation. -/
def external_call [calls : ExternalCalls] : ExternalFunction → ExtcallSem
  | .EF_external name sg => calls.external_functions_sem name sg
  | .EF_builtin name sg => builtin_or_external_sem name sg
  | .EF_runtime name sg => builtin_or_external_sem name sg
  | .EF_vload chunk => VolatileLoadSem chunk
  | .EF_vstore chunk => VolatileStoreSem chunk
  | .EF_malloc => ExtcallMallocSem
  | .EF_free => ExtcallFreeSem
  | .EF_memcpy sz al => ExtcallMemcpySem sz al
  | .EF_annot _ text targs => ExtcallAnnotSem text targs
  | .EF_annot_val _ text targ => ExtcallAnnotValSem text targ
  | .EF_inline_asm text sg _ => calls.inline_assembly_sem text sg
  | .EF_debug _ _ _ => ExtcallDebugSem

/-- `Events.external_call_spec`. -/
theorem external_call_spec [calls : ExternalCalls] (ef : ExternalFunction) :
    ExtcallProperties (external_call ef) (ef_sig ef) := by
  cases ef with
  | EF_external name sg => exact calls.external_functions_properties name sg
  | EF_builtin name sg => exact builtin_or_external_sem_ok name sg
  | EF_runtime name sg => exact builtin_or_external_sem_ok name sg
  | EF_vload chunk => exact volatile_load_ok chunk
  | EF_vstore chunk => exact volatile_store_ok chunk
  | EF_malloc => exact extcall_malloc_ok
  | EF_free => exact extcall_free_ok
  | EF_memcpy sz al => exact extcall_memcpy_ok sz al
  | EF_annot _ text targs => exact extcall_annot_ok text targs
  | EF_annot_val _ text targ => exact extcall_annot_val_ok text targ
  | EF_inline_asm text sg _ => exact calls.inline_assembly_properties text sg
  | EF_debug _ _ targs => exact extcall_debug_ok targs

/-- `Events.external_call_well_typed_gen`. -/
abbrev external_call_well_typed_gen [ExternalCalls] (ef : ExternalFunction) :=
  (external_call_spec ef).ec_well_typed

/-- `Events.external_call_symbols_preserved`. -/
abbrev external_call_symbols_preserved [ExternalCalls] (ef : ExternalFunction) :=
  (external_call_spec ef).ec_symbols_preserved

/-- `Events.external_call_valid_block`. -/
abbrev external_call_valid_block [ExternalCalls] (ef : ExternalFunction) :=
  (external_call_spec ef).ec_valid_block

/-- `Events.external_call_max_perm`. -/
abbrev external_call_max_perm [ExternalCalls] (ef : ExternalFunction) :=
  (external_call_spec ef).ec_max_perm

/-- `Events.external_call_readonly`. -/
abbrev external_call_readonly [ExternalCalls] (ef : ExternalFunction) :=
  (external_call_spec ef).ec_readonly

/-- `Events.external_call_mem_extends`. -/
abbrev external_call_mem_extends [ExternalCalls] (ef : ExternalFunction) :=
  (external_call_spec ef).ec_mem_extends

/-- `Events.external_call_mem_inject_gen`. -/
abbrev external_call_mem_inject_gen [ExternalCalls] (ef : ExternalFunction) :=
  (external_call_spec ef).ec_mem_inject

/-- `Events.external_call_trace_length`. -/
abbrev external_call_trace_length [ExternalCalls] (ef : ExternalFunction) :=
  (external_call_spec ef).ec_trace_length

/-- `Events.external_call_receptive`. -/
abbrev external_call_receptive [ExternalCalls] (ef : ExternalFunction) :=
  (external_call_spec ef).ec_receptive

/-- `Events.external_call_determ`. -/
abbrev external_call_determ [ExternalCalls] (ef : ExternalFunction) :=
  (external_call_spec ef).ec_determ

/-- `Events.external_call_well_typed`: project the external-call return
    `Xtype` to the ordinary weak type used by backend languages. -/
theorem external_call_well_typed [ExternalCalls] {ef : ExternalFunction}
    {ge : Senv.T} {vargs : List Val} {m₁ : Mem} {t : Trace}
    {vres : Val} {m₂ : Mem}
    (h : external_call ef ge vargs m₁ t vres m₂) :
    Val.has_type vres (proj_sig_res (ef_sig ef)) :=
  Val.has_proj_xtype vres (ef_sig ef).sig_res
    (external_call_well_typed_gen ef ge vargs m₁ t vres m₂ h)

/-- `Events.external_call_nextblock`: external calls never make the fresh
    block counter go backwards. -/
theorem external_call_nextblock [ExternalCalls] {ef : ExternalFunction}
    {ge : Senv.T} {vargs : List Val} {m₁ : Mem} {t : Trace}
    {vres : Val} {m₂ : Mem}
    (h : external_call ef ge vargs m₁ t vres m₂) :
    Pos.le m₁.nextblock m₂.nextblock := by
  apply Classical.byContradiction
  intro hnle
  have hlt : Pos.lt m₂.nextblock m₁.nextblock := by
    change ¬m₁.nextblock.toNat ≤ m₂.nextblock.toNat at hnle
    change m₂.nextblock.toNat < m₁.nextblock.toNat
    omega
  have hbad : Mem.valid_block m₂ m₂.nextblock :=
    external_call_valid_block ef ge vargs m₁ t vres m₂ m₂.nextblock h hlt
  exact (Pos.lt_irrefl m₂.nextblock) hbad

/-- `Events.meminj_preserves_globals`: backward-compatible specialization
    of `symbols_inject` to one unchanged global environment. -/
def meminj_preserves_globals {F V : Type} (ge : Genv.T F V)
    (f : Meminj) : Prop :=
  (∀ id b, Genv.find_symbol ge id = some b → f b = some (b, 0)) ∧
  (∀ b gv, Genv.find_var_info ge b = some gv → f b = some (b, 0)) ∧
  (∀ b₁ b₂ delta gv, Genv.find_var_info ge b₂ = some gv →
    f b₁ = some (b₂, delta) → b₂ = b₁)

/-- A global-preserving injection induces CompCert's general symbol-
    environment injection from a global environment to itself. -/
theorem meminj_preserves_globals_symbols_inject {F V : Type}
    {ge : Genv.T F V} {f : Meminj}
    (h : meminj_preserves_globals ge f) :
    symbols_inject f (Genv.to_senv ge) (Genv.to_senv ge) := by
  rcases h with ⟨hsym, hvar, hinv⟩
  refine ⟨fun _ => rfl, ?_, ?_, ?_⟩
  · intro id b₁ b₂ delta hf hfind
    have hfix := hsym id b₁ hfind
    have hp : (b₂, delta) = (b₁, 0) := Option.some.inj (hf.symm.trans hfix)
    injection hp with hb hd
    subst b₂
    subst delta
    exact ⟨rfl, hfind⟩
  · intro id b₁ _hpub hfind
    exact ⟨b₁, hsym id b₁ hfind, hfind⟩
  · intro b₁ b₂ delta hf
    change Genv.block_is_volatile ge b₂ = Genv.block_is_volatile ge b₁
    cases h₁ : Genv.find_var_info ge b₁ with
    | some gv =>
        have hfix := hvar b₁ gv h₁
        have hp : (b₂, delta) = (b₁, 0) :=
          Option.some.inj (hf.symm.trans hfix)
        injection hp with hb _
        subst b₂
        rfl
    | none =>
        cases h₂ : Genv.find_var_info ge b₂ with
        | none => simp [Genv.block_is_volatile, h₁, h₂]
        | some gv =>
            have hb := hinv b₁ b₂ delta gv h₂ hf
            subst b₂
            rw [h₁] at h₂

/-- `Events.external_call_mem_inject`: backward-compatible specialization
    of the general injection theorem to an unchanged global environment. -/
theorem external_call_mem_inject [ExternalCalls]
    {ef : ExternalFunction} {F V : Type} {ge : Genv.T F V}
    {vargs : List Val} {m₁ : Mem} {t : Trace} {vres : Val} {m₂ : Mem}
    {f : Meminj} {m₁' : Mem} {vargs' : List Val}
    (hglobals : meminj_preserves_globals ge f)
    (hcall : external_call ef (Genv.to_senv ge) vargs m₁ t vres m₂)
    (hmem : Mem.inject f m₁ m₁')
    (hargs : Val.inject_list f vargs vargs') :
    ∃ f' vres' m₂',
      external_call ef (Genv.to_senv ge) vargs' m₁' t vres' m₂' ∧
      Val.inject f' vres vres' ∧ Mem.inject f' m₂ m₂' ∧
      Mem.unchanged_on (loc_unmapped f) m₁ m₂ ∧
      Mem.unchanged_on (loc_out_of_reach f m₁) m₁' m₂' ∧
      inject_incr f f' ∧ inject_separated f f' m₁ m₁' :=
  external_call_mem_inject_gen ef
    (Genv.to_senv ge) (Genv.to_senv ge) vargs m₁ t vres m₂ f m₁' vargs'
    (meminj_preserves_globals_symbols_inject hglobals) hcall hmem hargs

/-- `Events.external_call_match_traces`. -/
theorem external_call_match_traces [ExternalCalls] {ef : ExternalFunction}
    {ge : Senv.T} {vargs : List Val} {m : Mem}
    {t₁ t₂ : Trace} {vres₁ vres₂ : Val} {m₁ m₂ : Mem}
    (h₁ : external_call ef ge vargs m t₁ vres₁ m₁)
    (h₂ : external_call ef ge vargs m t₂ vres₂ m₂) :
    MatchTraces ge t₁ t₂ :=
  (external_call_determ ef ge vargs m t₁ vres₁ m₁ t₂ vres₂ m₂ h₁ h₂).1

/-- `Events.external_call_deterministic`. -/
theorem external_call_deterministic [ExternalCalls] {ef : ExternalFunction}
    {ge : Senv.T} {vargs : List Val} {m : Mem} {t : Trace}
    {vres₁ vres₂ : Val} {m₁ m₂ : Mem}
    (h₁ : external_call ef ge vargs m t vres₁ m₁)
    (h₂ : external_call ef ge vargs m t vres₂ m₂) :
    vres₁ = vres₂ ∧ m₁ = m₂ :=
  (external_call_determ ef ge vargs m t vres₁ m₁ t vres₂ m₂ h₁ h₂).2 rfl

/-! ## Evaluation of builtin arguments -/

/-- `Events.eval_builtin_arg`: evaluation of a backend builtin argument in
    a symbol environment, register environment, stack pointer, and memory. -/
inductive EvalBuiltinArg {A : Type u} (ge : Senv.T) (e : A → Val)
    (sp : Val) (m : Mem) : BuiltinArg A → Val → Prop where
  | eval_BA (x : A) : EvalBuiltinArg ge e sp m (.BA x) (e x)
  | eval_BA_int (n : Int32) : EvalBuiltinArg ge e sp m (.BA_int n) (.Vint n)
  | eval_BA_long (n : Int64) : EvalBuiltinArg ge e sp m (.BA_long n) (.Vlong n)
  | eval_BA_float (n : Float) : EvalBuiltinArg ge e sp m (.BA_float n) (.Vfloat n)
  | eval_BA_single (n : Float32') :
      EvalBuiltinArg ge e sp m (.BA_single n) (.Vsingle n)
  | eval_BA_loadstack (chunk : MemoryChunk) (ofs : Ptrofs) (v : Val)
      (hload : Mem.loadv chunk m (Val.offset_ptr sp ofs) = some v) :
      EvalBuiltinArg ge e sp m (.BA_loadstack chunk ofs) v
  | eval_BA_addrstack (ofs : Ptrofs) :
      EvalBuiltinArg ge e sp m (.BA_addrstack ofs) (Val.offset_ptr sp ofs)
  | eval_BA_loadglobal (chunk : MemoryChunk) (id : Ident) (ofs : Ptrofs)
      (v : Val) (hload : Mem.loadv chunk m (Senv.symbol_address ge id ofs) = some v) :
      EvalBuiltinArg ge e sp m (.BA_loadglobal chunk id ofs) v
  | eval_BA_addrglobal (id : Ident) (ofs : Ptrofs) :
      EvalBuiltinArg ge e sp m (.BA_addrglobal id ofs)
        (Senv.symbol_address ge id ofs)
  | eval_BA_splitlong (hi lo : BuiltinArg A) (vhi vlo : Val)
      (hhi : EvalBuiltinArg ge e sp m hi vhi)
      (hlo : EvalBuiltinArg ge e sp m lo vlo) :
      EvalBuiltinArg ge e sp m (.BA_splitlong hi lo)
        (Val.longofwords vhi vlo)
  | eval_BA_addptr (a₁ a₂ : BuiltinArg A) (v₁ v₂ : Val)
      (h₁ : EvalBuiltinArg ge e sp m a₁ v₁)
      (h₂ : EvalBuiltinArg ge e sp m a₂ v₂) :
      EvalBuiltinArg ge e sp m (.BA_addptr a₁ a₂)
        (if Archi.ptr64 then Val.addl v₁ v₂ else Val.add v₁ v₂)

/-- `Events.eval_builtin_args`. -/
abbrev EvalBuiltinArgs {A : Type u} (ge : Senv.T) (e : A → Val)
    (sp : Val) (m : Mem) (al : List (BuiltinArg A)) (vl : List Val) : Prop :=
  ListForall2 (EvalBuiltinArg ge e sp m) al vl

/-- `Events.eval_builtin_arg_determ`. -/
theorem eval_builtin_arg_determ {A : Type u} {ge : Senv.T} {e : A → Val}
    {sp : Val} {m : Mem} {a : BuiltinArg A} {v : Val}
    (h : EvalBuiltinArg ge e sp m a v) :
    ∀ {v'}, EvalBuiltinArg ge e sp m a v' → v' = v := by
  induction h <;> intro v' h' <;> cases h' <;> simp_all

/-- `Events.eval_builtin_args_determ`. -/
theorem eval_builtin_args_determ {A : Type u} {ge : Senv.T} {e : A → Val}
    {sp : Val} {m : Mem} {al : List (BuiltinArg A)} {vl : List Val}
    (h : EvalBuiltinArgs ge e sp m al vl) :
    ∀ {vl'}, EvalBuiltinArgs ge e sp m al vl' → vl' = vl := by
  induction h with
  | nil =>
      intro vl' h'
      cases h'
      rfl
  | cons ha ht iht =>
      intro vl' h'
      cases h' with
      | cons ha' ht' =>
          have hv := eval_builtin_arg_determ ha ha'
          have hvs := iht ht'
          subst_vars
          rfl

/-- `Events.builtin_arg_depends_on_memory`. -/
def builtin_arg_depends_on_memory {A : Type u} : BuiltinArg A → Bool
  | .BA_loadstack _ _ | .BA_loadglobal _ _ _ => true
  | .BA_splitlong a₁ a₂ | .BA_addptr a₁ a₂ =>
      builtin_arg_depends_on_memory a₁ || builtin_arg_depends_on_memory a₂
  | _ => false

/-- `Events.builtin_arg_depends_on_memory_correct`. -/
theorem builtin_arg_depends_on_memory_correct {A : Type u}
    (m' : Mem) {ge : Senv.T} {e : A → Val} {sp : Val} {m : Mem}
    {ba : BuiltinArg A} {v : Val} (hev : EvalBuiltinArg ge e sp m ba v)
    (hmem : builtin_arg_depends_on_memory ba = false) :
    EvalBuiltinArg ge e sp m' ba v := by
  induction hev with
  | eval_BA x => exact .eval_BA x
  | eval_BA_int n => exact .eval_BA_int n
  | eval_BA_long n => exact .eval_BA_long n
  | eval_BA_float n => exact .eval_BA_float n
  | eval_BA_single n => exact .eval_BA_single n
  | eval_BA_loadstack => simp [builtin_arg_depends_on_memory] at hmem
  | eval_BA_addrstack ofs => exact .eval_BA_addrstack ofs
  | eval_BA_loadglobal => simp [builtin_arg_depends_on_memory] at hmem
  | eval_BA_addrglobal id ofs => exact .eval_BA_addrglobal id ofs
  | eval_BA_splitlong hi lo vhi vlo hhi hlo ihhi ihlo =>
      simp only [builtin_arg_depends_on_memory, Bool.or_eq_false_iff] at hmem
      exact .eval_BA_splitlong hi lo vhi vlo (ihhi hmem.1) (ihlo hmem.2)
  | eval_BA_addptr a₁ a₂ v₁ v₂ h₁ h₂ ih₁ ih₂ =>
      simp only [builtin_arg_depends_on_memory, Bool.or_eq_false_iff] at hmem
      exact .eval_BA_addptr a₁ a₂ v₁ v₂ (ih₁ hmem.1) (ih₂ hmem.2)

/-- `Events.builtin_args_depends_on_memory`. -/
def builtin_args_depends_on_memory {A : Type u} (bal : List (BuiltinArg A)) : Bool :=
  bal.any builtin_arg_depends_on_memory

/-- `Events.builtin_args_depends_on_memory_correct`. -/
theorem builtin_args_depends_on_memory_correct {A : Type u} (m' : Mem)
    {ge : Senv.T} {e : A → Val} {sp : Val} {m : Mem}
    {bal : List (BuiltinArg A)} {vl : List Val}
    (hev : EvalBuiltinArgs ge e sp m bal vl)
    (hmem : builtin_args_depends_on_memory bal = false) :
    EvalBuiltinArgs ge e sp m' bal vl := by
  induction hev with
  | nil => exact .nil
  | cons ha ht iht =>
      simp only [builtin_args_depends_on_memory, List.any_cons,
        Bool.or_eq_false_iff] at hmem
      exact .cons (builtin_arg_depends_on_memory_correct m' ha hmem.1)
        (iht hmem.2)

/-- `Events.eval_builtin_arg_preserved`. -/
theorem eval_builtin_arg_preserved {A F₁ V₁ F₂ V₂ : Type u}
    {ge₁ : Genv.T F₁ V₁} {ge₂ : Genv.T F₂ V₂} {e : A → Val}
    {sp : Val} {m : Mem} {a : BuiltinArg A} {v : Val}
    (hsym : ∀ id, Genv.find_symbol ge₂ id = Genv.find_symbol ge₁ id)
    (hev : EvalBuiltinArg (Genv.to_senv ge₁) e sp m a v) :
    EvalBuiltinArg (Genv.to_senv ge₂) e sp m a v := by
  have haddr (id : Ident) (ofs : Ptrofs) :
      Senv.symbol_address (Genv.to_senv ge₂) id ofs =
        Senv.symbol_address (Genv.to_senv ge₁) id ofs := by
    simp only [Senv.symbol_address, Genv.to_senv]
    rw [hsym id]
  induction hev with
  | eval_BA x => exact .eval_BA x
  | eval_BA_int n => exact .eval_BA_int n
  | eval_BA_long n => exact .eval_BA_long n
  | eval_BA_float n => exact .eval_BA_float n
  | eval_BA_single n => exact .eval_BA_single n
  | eval_BA_loadstack chunk ofs v hload => exact .eval_BA_loadstack chunk ofs v hload
  | eval_BA_addrstack ofs => exact .eval_BA_addrstack ofs
  | eval_BA_loadglobal chunk id ofs v hload =>
      exact EvalBuiltinArg.eval_BA_loadglobal chunk id ofs v
        (by simpa only [haddr id ofs] using hload)
  | eval_BA_addrglobal id ofs =>
      simpa only [haddr id ofs] using
        (EvalBuiltinArg.eval_BA_addrglobal
          (ge := Genv.to_senv ge₂) (e := e) (sp := sp) (m := m) id ofs)
  | eval_BA_splitlong hi lo vhi vlo _ _ ihhi ihlo =>
      exact .eval_BA_splitlong hi lo vhi vlo ihhi ihlo
  | eval_BA_addptr a₁ a₂ v₁ v₂ _ _ ih₁ ih₂ =>
      exact .eval_BA_addptr a₁ a₂ v₁ v₂ ih₁ ih₂

/-- `Events.eval_builtin_args_preserved`. -/
theorem eval_builtin_args_preserved {A F₁ V₁ F₂ V₂ : Type u}
    {ge₁ : Genv.T F₁ V₁} {ge₂ : Genv.T F₂ V₂} {e : A → Val}
    {sp : Val} {m : Mem} {al : List (BuiltinArg A)} {vl : List Val}
    (hsym : ∀ id, Genv.find_symbol ge₂ id = Genv.find_symbol ge₁ id)
    (hev : EvalBuiltinArgs (Genv.to_senv ge₁) e sp m al vl) :
    EvalBuiltinArgs (Genv.to_senv ge₂) e sp m al vl := by
  induction hev with
  | nil => exact .nil
  | cons ha _ iht => exact .cons (eval_builtin_arg_preserved hsym ha) iht

/-- `Events.eval_builtin_arg_lessdef`. -/
theorem eval_builtin_arg_lessdef {A : Type u} {ge : Senv.T}
    {e₁ e₂ : A → Val} {sp : Val} {m₁ m₂ : Mem}
    (henv : ∀ x, Val.lessdef (e₁ x) (e₂ x))
    (hm : Mem.«extends» m₁ m₂) {a : BuiltinArg A} {v₁ : Val}
    (hev : EvalBuiltinArg ge e₁ sp m₁ a v₁) :
    ∃ v₂, EvalBuiltinArg ge e₂ sp m₂ a v₂ ∧ Val.lessdef v₁ v₂ := by
  induction hev with
  | eval_BA x => exact ⟨e₂ x, .eval_BA x, henv x⟩
  | eval_BA_int n => exact ⟨.Vint n, .eval_BA_int n, .lessdef_refl _⟩
  | eval_BA_long n => exact ⟨.Vlong n, .eval_BA_long n, .lessdef_refl _⟩
  | eval_BA_float n => exact ⟨.Vfloat n, .eval_BA_float n, .lessdef_refl _⟩
  | eval_BA_single n => exact ⟨.Vsingle n, .eval_BA_single n, .lessdef_refl _⟩
  | eval_BA_loadstack chunk ofs v hload =>
      obtain ⟨v', hload', hv⟩ := Mem.loadv_extends hm hload (.lessdef_refl _)
      exact ⟨v', .eval_BA_loadstack chunk ofs v' hload', hv⟩
  | eval_BA_addrstack ofs =>
      exact ⟨Val.offset_ptr sp ofs, .eval_BA_addrstack ofs, .lessdef_refl _⟩
  | eval_BA_loadglobal chunk id ofs v hload =>
      obtain ⟨v', hload', hv⟩ := Mem.loadv_extends hm hload (.lessdef_refl _)
      exact ⟨v', .eval_BA_loadglobal chunk id ofs v' hload', hv⟩
  | eval_BA_addrglobal id ofs =>
      exact ⟨Senv.symbol_address ge id ofs, .eval_BA_addrglobal id ofs,
        .lessdef_refl _⟩
  | eval_BA_splitlong hi lo vhi vlo _ _ ihhi ihlo =>
      obtain ⟨vhi', hhi', ldhi⟩ := ihhi
      obtain ⟨vlo', hlo', ldlo⟩ := ihlo
      exact ⟨Val.longofwords vhi' vlo',
        .eval_BA_splitlong hi lo vhi' vlo' hhi' hlo',
        Val.longofwords_lessdef vhi vlo vhi' vlo' ldhi ldlo⟩
  | eval_BA_addptr a₁ a₂ v₁ v₂ _ _ ih₁ ih₂ =>
      obtain ⟨v₁', h₁', ld₁⟩ := ih₁
      obtain ⟨v₂', h₂', ld₂⟩ := ih₂
      refine ⟨if Archi.ptr64 then Val.addl v₁' v₂' else Val.add v₁' v₂',
        .eval_BA_addptr a₁ a₂ v₁' v₂' h₁' h₂', ?_⟩
      cases hptr : Archi.ptr64
      · exact Val.add_lessdef v₁ v₁' v₂ v₂' ld₁ ld₂
      · exact Val.addl_lessdef v₁ v₁' v₂ v₂' ld₁ ld₂

/-- `Events.eval_builtin_args_lessdef`. -/
theorem eval_builtin_args_lessdef {A : Type u} {ge : Senv.T}
    {e₁ e₂ : A → Val} {sp : Val} {m₁ m₂ : Mem}
    (henv : ∀ x, Val.lessdef (e₁ x) (e₂ x))
    (hm : Mem.«extends» m₁ m₂) {al : List (BuiltinArg A)} {vl₁ : List Val}
    (hev : EvalBuiltinArgs ge e₁ sp m₁ al vl₁) :
    ∃ vl₂, EvalBuiltinArgs ge e₂ sp m₂ al vl₂ ∧
      Val.lessdef_list vl₁ vl₂ := by
  induction hev with
  | nil => exact ⟨[], .nil, .lessdef_list_nil⟩
  | cons ha ht iht =>
      obtain ⟨v', hv', ldv⟩ := eval_builtin_arg_lessdef henv hm ha
      obtain ⟨vl', hvl', ldvl⟩ := iht
      exact ⟨v' :: vl', .cons hv' hvl', .lessdef_list_cons ldv ldvl⟩

end LCC
