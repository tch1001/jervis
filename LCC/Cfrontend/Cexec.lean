/-
  LCC — Lean C Compiler
  Port of CompCert `cfrontend/Cexec.v`.

  Executable animation of the CompCert C semantics.
-/
import LCC.Common.Determinism
import LCC.Cfrontend.Cstrategy

namespace LCC
namespace Cexec

open Ctypes Cop Csyntax Csem Cstrategy

/-! ## Recognizing values and locations -/

def is_val : expr → Option (Val × Ctypes.type)
  | .Eval v ty => some (v, ty)
  | _ => none

theorem is_val_inv {a : expr} {v : Val} {ty : Ctypes.type}
    (h : is_val a = some (v, ty)) :
    a = .Eval v ty := by
  cases a <;> simp [is_val] at h
  rcases h with ⟨rfl, rfl⟩
  rfl

def is_loc : expr → Option (Block × Ptrofs × bitfield × Ctypes.type)
  | .Eloc b ofs bf ty => some (b, ofs, bf, ty)
  | _ => none

theorem is_loc_inv {a : expr} {b : Block} {ofs : Ptrofs}
    {bf : bitfield} {ty : Ctypes.type}
    (h : is_loc a = some (b, ofs, bf, ty)) :
    a = .Eloc b ofs bf ty := by
  cases a <;> simp [is_loc] at h
  rcases h with ⟨rfl, rfl, rfl, rfl⟩
  rfl

def is_val_list : exprlist → Option (List (Val × Ctypes.type))
  | .Enil => some []
  | .Econs a al => do
      let vt ← is_val a
      let vtl ← is_val_list al
      some (vt :: vtl)

def is_skip (s : statement) : Decidable (s = .Sskip) := by
  cases s
  · exact isTrue rfl
  all_goals
    exact isFalse (by intro h; cases h)

/-! ## Events, volatile accesses, and external calls -/

section EXEC

variable (ge : Csem.genv)

def eventval_of_val (v : Val) (t : Typ) : Option Eventval :=
  match v with
  | .Vint i => if t = .Tint then some (.EVint i) else none
  | .Vfloat f => if t = .Tfloat then some (.EVfloat f) else none
  | .Vsingle f => if t = .Tsingle then some (.EVsingle f) else none
  | .Vlong n => if t = .Tlong then some (.EVlong n) else none
  | .Vptr b ofs => do
      let id ← Genv.invert_symbol ge.genv_genv b
      if Genv.public_symbol ge.genv_genv id then
        if t = Tptr then some (.EVptr_global id ofs) else none
      else none
  | _ => none

def list_eventval_of_val : List Val → List Typ → Option (List Eventval)
  | [], [] => some []
  | v :: vl, t :: tl => do
      let ev ← eventval_of_val ge v t
      let evl ← list_eventval_of_val vl tl
      some (ev :: evl)
  | _, _ => none

def val_of_eventval (ev : Eventval) (t : Typ) : Option Val :=
  match ev with
  | .EVint i => if t = .Tint then some (.Vint i) else none
  | .EVfloat f => if t = .Tfloat then some (.Vfloat f) else none
  | .EVsingle f => if t = .Tsingle then some (.Vsingle f) else none
  | .EVlong n => if t = .Tlong then some (.Vlong n) else none
  | .EVptr_global id ofs =>
      if Genv.public_symbol ge.genv_genv id then
        if t = Tptr then
          match Genv.find_symbol ge.genv_genv id with
          | some b => some (.Vptr b ofs)
          | none => none
        else none
      else none

theorem eventval_of_val_sound {v : Val} {t : Typ} {ev : Eventval}
    (h : eventval_of_val ge v t = some ev) :
    EventvalMatch ge ev t v := by
  cases v with
  | Vundef => simp [eventval_of_val] at h
  | Vint i =>
      by_cases ht : t = .Tint
      · subst t
        simp [eventval_of_val] at h
        subst ev
        exact .ev_match_int i
      · simp [eventval_of_val, ht] at h
  | Vlong i =>
      by_cases ht : t = .Tlong
      · subst t
        simp [eventval_of_val] at h
        subst ev
        exact .ev_match_long i
      · simp [eventval_of_val, ht] at h
  | Vfloat f =>
      by_cases ht : t = .Tfloat
      · subst t
        simp [eventval_of_val] at h
        subst ev
        exact .ev_match_float f
      · simp [eventval_of_val, ht] at h
  | Vsingle f =>
      by_cases ht : t = .Tsingle
      · subst t
        simp [eventval_of_val] at h
        subst ev
        exact .ev_match_single f
      · simp [eventval_of_val, ht] at h
  | Vptr b ofs =>
      cases hi : Genv.invert_symbol ge.genv_genv b with
      | none => simp [eventval_of_val, hi] at h
      | some id =>
          cases hp : Genv.public_symbol ge.genv_genv id with
          | false => simp [eventval_of_val, hi, hp] at h
          | true =>
              by_cases ht : t = Tptr
              · subst t
                simp [eventval_of_val, hi, hp] at h
                subst ev
                exact EventvalMatch.ev_match_ptr id b ofs
                  (by simpa [Genv.to_senv] using hp)
                  (by simpa [Genv.to_senv] using
                    (Genv.invert_find_symbol hi))
              · simp [eventval_of_val, hi, ht] at h

theorem eventval_of_val_complete {ev : Eventval} {t : Typ} {v : Val}
    (h : EventvalMatch ge ev t v) :
    eventval_of_val ge v t = some ev := by
  cases h with
  | ev_match_int i => simp [eventval_of_val]
  | ev_match_long i => simp [eventval_of_val]
  | ev_match_float f => simp [eventval_of_val]
  | ev_match_single f => simp [eventval_of_val]
  | ev_match_ptr id b ofs hpub hfind =>
      change Genv.public_symbol ge.genv_genv id = true at hpub
      change Genv.find_symbol ge.genv_genv id = some b at hfind
      simp [eventval_of_val, Genv.find_invert_symbol hfind, hpub]

theorem list_eventval_of_val_sound {vl : List Val} {tl : List Typ}
    {evl : List Eventval}
    (h : list_eventval_of_val ge vl tl = some evl) :
    EventvalListMatch ge evl tl vl := by
  induction vl generalizing tl evl with
  | nil =>
      cases tl <;> simp [list_eventval_of_val] at h
      subst evl
      exact .evl_match_nil
  | cons v vl ih =>
      cases tl with
      | nil => simp [list_eventval_of_val] at h
      | cons t tl =>
          cases hv : eventval_of_val ge v t with
          | none => simp [list_eventval_of_val, hv] at h
          | some ev =>
              cases hvl : list_eventval_of_val ge vl tl with
              | none => simp [list_eventval_of_val, hv, hvl] at h
              | some evs =>
                  simp [list_eventval_of_val, hv, hvl] at h
                  subst evl
                  exact .evl_match_cons (eventval_of_val_sound ge hv) (ih hvl)

theorem list_eventval_of_val_complete {evl : List Eventval} {tl : List Typ}
    {vl : List Val} (h : EventvalListMatch ge evl tl vl) :
    list_eventval_of_val ge vl tl = some evl := by
  induction h with
  | evl_match_nil => rfl
  | evl_match_cons hhead _ ih =>
      simp [list_eventval_of_val, eventval_of_val_complete ge hhead, ih]

theorem val_of_eventval_sound {ev : Eventval} {t : Typ} {v : Val}
    (h : val_of_eventval ge ev t = some v) :
    EventvalMatch ge ev t v := by
  cases ev with
  | EVint i =>
      by_cases ht : t = .Tint
      · subst t
        simp [val_of_eventval] at h
        subst v
        exact .ev_match_int i
      · simp [val_of_eventval, ht] at h
  | EVlong i =>
      by_cases ht : t = .Tlong
      · subst t
        simp [val_of_eventval] at h
        subst v
        exact .ev_match_long i
      · simp [val_of_eventval, ht] at h
  | EVfloat f =>
      by_cases ht : t = .Tfloat
      · subst t
        simp [val_of_eventval] at h
        subst v
        exact .ev_match_float f
      · simp [val_of_eventval, ht] at h
  | EVsingle f =>
      by_cases ht : t = .Tsingle
      · subst t
        simp [val_of_eventval] at h
        subst v
        exact .ev_match_single f
      · simp [val_of_eventval, ht] at h
  | EVptr_global id ofs =>
      cases hp : Genv.public_symbol ge.genv_genv id with
      | false => simp [val_of_eventval, hp] at h
      | true =>
          by_cases ht : t = Tptr
          · subst t
            cases hf : Genv.find_symbol ge.genv_genv id with
            | none => simp [val_of_eventval, hp, hf] at h
            | some b =>
                simp [val_of_eventval, hp, hf] at h
                subst v
                exact EventvalMatch.ev_match_ptr id b ofs
                  (by simpa [Genv.to_senv] using hp)
                  (by simpa [Genv.to_senv] using hf)
          · simp [val_of_eventval, hp, ht] at h

theorem val_of_eventval_complete {ev : Eventval} {t : Typ} {v : Val}
    (h : EventvalMatch ge ev t v) :
    val_of_eventval ge ev t = some v := by
  cases h with
  | ev_match_int i => simp [val_of_eventval]
  | ev_match_long i => simp [val_of_eventval]
  | ev_match_float f => simp [val_of_eventval]
  | ev_match_single f => simp [val_of_eventval]
  | ev_match_ptr id b ofs hpub hfind =>
      change Genv.public_symbol ge.genv_genv id = true at hpub
      change Genv.find_symbol ge.genv_genv id = some b at hfind
      simp [val_of_eventval, hpub, hfind]

/-! ### Volatile memory accesses -/

def do_volatile_load (w : World) (chunk : MemoryChunk) (m : Mem)
    (b : Block) (ofs : Ptrofs) : Option (World × Trace × Val) :=
  if Genv.block_is_volatile ge.genv_genv b then do
    let id ← Genv.invert_symbol ge.genv_genv b
    let (res, w') ← nextworld_vload w chunk id ofs
    let vres ← val_of_eventval ge res (type_of_chunk chunk)
    some (w', [.Event_vload chunk id ofs res], Val.load_result chunk vres)
  else do
    let v ← Mem.loadv chunk m (.Vptr b ofs)
    some (w, E0, v)

def do_volatile_store (w : World) (chunk : MemoryChunk) (m : Mem)
    (b : Block) (ofs : Ptrofs) (v : Val) :
    Option (World × Trace × Mem × Val) :=
  if Genv.block_is_volatile ge.genv_genv b then do
    let id ← Genv.invert_symbol ge.genv_genv b
    let ev ← eventval_of_val ge (Val.load_result chunk v) (type_of_chunk chunk)
    let w' ← nextworld_vstore w chunk id ofs ev
    some (w', [.Event_vstore chunk id ofs ev], m, v)
  else do
    let m' ← Mem.storev chunk m (.Vptr b ofs) v
    some (w, E0, m', v)

theorem do_volatile_load_sound {w : World} {chunk : MemoryChunk} {m : Mem}
    {b : Block} {ofs : Ptrofs} {w' : World} {t : Trace} {v : Val}
    (h : do_volatile_load ge w chunk m b ofs = some (w', t, v)) :
    VolatileLoad ge chunk m b ofs t v ∧ PossibleTrace w t w' := by
  cases hvol : Genv.block_is_volatile ge.genv_genv b with
  | false =>
      cases hload : Mem.loadv chunk m (.Vptr b ofs) with
      | none => simp [do_volatile_load, hvol, hload] at h
      | some v₀ =>
          simp [do_volatile_load, hvol, hload] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          constructor
          · exact .volatile_load_nonvol chunk m b ofs v₀
              (by simpa [Genv.to_senv] using hvol) hload
          · exact .possible_trace_nil w
  | true =>
      cases hi : Genv.invert_symbol ge.genv_genv b with
      | none => simp [do_volatile_load, hvol, hi] at h
      | some id =>
          cases hn : nextworld_vload w chunk id ofs with
          | none => simp [do_volatile_load, hvol, hi, hn] at h
          | some p =>
              rcases p with ⟨ev, w₀⟩
              cases hv : val_of_eventval ge ev (type_of_chunk chunk) with
              | none => simp [do_volatile_load, hvol, hi, hn, hv] at h
              | some v₀ =>
                  simp [do_volatile_load, hvol, hi, hn, hv] at h
                  rcases h with ⟨rfl, rfl, rfl⟩
                  constructor
                  · exact .volatile_load_vol chunk m b ofs id ev v₀
                      (by simpa [Genv.to_senv] using hvol)
                      (by simpa [Genv.to_senv] using
                        (Genv.invert_find_symbol hi))
                      (val_of_eventval_sound ge hv)
                  · exact .possible_trace_cons
                      (.possible_event_vload w chunk id ofs ev w₀ hn)
                      (.possible_trace_nil w₀)

theorem do_volatile_load_complete {w : World} {chunk : MemoryChunk} {m : Mem}
    {b : Block} {ofs : Ptrofs} {w' : World} {t : Trace} {v : Val}
    (hload : VolatileLoad ge chunk m b ofs t v)
    (htrace : PossibleTrace w t w') :
    do_volatile_load ge w chunk m b ofs = some (w', t, v) := by
  cases hload with
  | volatile_load_vol id ev v hvol hfind hmatch =>
      change Genv.block_is_volatile ge.genv_genv b = true at hvol
      change Genv.find_symbol ge.genv_genv id = some b at hfind
      cases htrace with
      | possible_trace_cons he htail =>
          cases he with
          | possible_event_vload _ _ _ _ _ hn =>
              cases htail
              simp [do_volatile_load, hvol,
                Genv.find_invert_symbol hfind, hn,
                val_of_eventval_complete ge hmatch]
  | volatile_load_nonvol v hvol hmem =>
      change Genv.block_is_volatile ge.genv_genv b = false at hvol
      cases htrace
      simp [do_volatile_load, hvol, hmem]

theorem do_volatile_store_sound {w : World} {chunk : MemoryChunk} {m : Mem}
    {b : Block} {ofs : Ptrofs} {v : Val} {w' : World} {t : Trace}
    {m' : Mem} {v' : Val}
    (h : do_volatile_store ge w chunk m b ofs v = some (w', t, m', v')) :
    VolatileStore ge chunk m b ofs v t m' ∧
      PossibleTrace w t w' ∧ v' = v := by
  cases hvol : Genv.block_is_volatile ge.genv_genv b with
  | false =>
      cases hstore : Mem.storev chunk m (.Vptr b ofs) v with
      | none => simp [do_volatile_store, hvol, hstore] at h
      | some m₀ =>
          simp [do_volatile_store, hvol, hstore] at h
          rcases h with ⟨rfl, rfl, rfl, rfl⟩
          exact ⟨.volatile_store_nonvol chunk m b ofs v m₀
              (by simpa [Genv.to_senv] using hvol) hstore,
            .possible_trace_nil w, rfl⟩
  | true =>
      cases hi : Genv.invert_symbol ge.genv_genv b with
      | none => simp [do_volatile_store, hvol, hi] at h
      | some id =>
          cases hev : eventval_of_val ge (Val.load_result chunk v)
              (type_of_chunk chunk) with
          | none => simp [do_volatile_store, hvol, hi, hev] at h
          | some ev =>
              cases hn : nextworld_vstore w chunk id ofs ev with
              | none => simp [do_volatile_store, hvol, hi, hev, hn] at h
              | some w₀ =>
                  simp [do_volatile_store, hvol, hi, hev, hn] at h
                  rcases h with ⟨rfl, rfl, rfl, rfl⟩
                  exact ⟨.volatile_store_vol chunk m b ofs id ev v
                      (by simpa [Genv.to_senv] using hvol)
                      (by simpa [Genv.to_senv] using
                        (Genv.invert_find_symbol hi))
                      (eventval_of_val_sound ge hev),
                    .possible_trace_cons
                      (.possible_event_vstore w chunk id ofs ev w₀ hn)
                      (.possible_trace_nil w₀), rfl⟩

theorem do_volatile_store_complete {w : World} {chunk : MemoryChunk} {m : Mem}
    {b : Block} {ofs : Ptrofs} {v : Val} {w' : World} {t : Trace}
    {m' : Mem} (hstore : VolatileStore ge chunk m b ofs v t m')
    (htrace : PossibleTrace w t w') :
    do_volatile_store ge w chunk m b ofs v = some (w', t, m', v) := by
  cases hstore with
  | volatile_store_vol id ev v hvol hfind hmatch =>
      change Genv.block_is_volatile ge.genv_genv b = true at hvol
      change Genv.find_symbol ge.genv_genv id = some b at hfind
      cases htrace with
      | possible_trace_cons he htail =>
          cases he with
          | possible_event_vstore _ _ _ _ _ hn =>
              cases htail
              simp [do_volatile_store, hvol,
                Genv.find_invert_symbol hfind,
                eventval_of_val_complete ge hmatch, hn]
  | volatile_store_nonvol v m' hvol hmem =>
      change Genv.block_is_volatile ge.genv_genv b = false at hvol
      cases htrace
      simp [do_volatile_store, hvol, hmem]

/-! ### Accessing locations -/

def do_deref_loc (w : World) (ty : Ctypes.type) (m : Mem)
    (b : Block) (ofs : Ptrofs) (bf : bitfield) :
    Option (World × Trace × Val) :=
  match bf with
  | .Full =>
      match access_mode ty with
      | .By_value chunk =>
          if type_is_volatile ty then
            do_volatile_load ge w chunk m b ofs
          else do
            let v ← Mem.loadv chunk m (.Vptr b ofs)
            some (w, E0, v)
      | .By_reference | .By_copy => some (w, E0, .Vptr b ofs)
      | .By_nothing => none
  | .Bits sz sg pos width =>
      if 0 ≤ pos ∧ 0 < width ∧ width ≤ bitsize_intsize sz ∧
          pos + width ≤ bitsize_carrier sz then
        match ty with
        | .Tint sz₁ sg₁ _ =>
            if sz₁ = sz ∧
                sg₁ = (if width < bitsize_intsize sz then .Signed else sg) then
              match Mem.loadv (chunk_for_carrier sz) m (.Vptr b ofs) with
              | some (.Vint c) =>
                  some (w, E0, .Vint (bitfield_extract sz sg pos width c))
              | _ => none
            else none
        | _ => none
      else none

def assign_copy_ok (ty : Ctypes.type) (b : Block) (ofs : Ptrofs)
    (b' : Block) (ofs' : Ptrofs) : Prop :=
  alignof_blockcopy ge.genv_cenv ty ∣ POfs.unsigned ofs' ∧
  alignof_blockcopy ge.genv_cenv ty ∣ POfs.unsigned ofs ∧
  (b' ≠ b ∨ POfs.unsigned ofs' = POfs.unsigned ofs ∨
    POfs.unsigned ofs' + sizeof ge.genv_cenv ty ≤ POfs.unsigned ofs ∨
    POfs.unsigned ofs + sizeof ge.genv_cenv ty ≤ POfs.unsigned ofs')

def check_assign_copy (ty : Ctypes.type) (b : Block) (ofs : Ptrofs)
    (b' : Block) (ofs' : Ptrofs) :
    Decidable (assign_copy_ok ge ty b ofs b' ofs') :=
  match Int.decidableDvd (alignof_blockcopy ge.genv_cenv ty)
      (POfs.unsigned ofs') with
  | isFalse h => isFalse (fun hall => h hall.1)
  | isTrue h₁ =>
      match Int.decidableDvd (alignof_blockcopy ge.genv_cenv ty)
          (POfs.unsigned ofs) with
      | isFalse h => isFalse (fun hall => h hall.2.1)
      | isTrue h₂ =>
          match inferInstanceAs (Decidable
            (b' ≠ b ∨ POfs.unsigned ofs' = POfs.unsigned ofs ∨
              POfs.unsigned ofs' + sizeof ge.genv_cenv ty ≤ POfs.unsigned ofs ∨
              POfs.unsigned ofs + sizeof ge.genv_cenv ty ≤ POfs.unsigned ofs')) with
          | isFalse h => isFalse (fun hall => h hall.2.2)
          | isTrue h₃ => isTrue ⟨h₁, h₂, h₃⟩

private def bitfield_insert (pos width : Int) (n p : Int32) : Int32 :=
  let mask := I32.shl (I32.repr ((2 : Int) ^ width.toNat - 1)) (I32.repr pos)
  I32.or (I32.shl (I32.zero_ext width.toNat p) (I32.repr pos))
    (I32.and n (I32.not mask))

def do_assign_loc (w : World) (ty : Ctypes.type) (m : Mem)
    (b : Block) (ofs : Ptrofs) (bf : bitfield) (v : Val) :
    Option (World × Trace × Mem × Val) :=
  match bf with
  | .Full =>
      match access_mode ty with
      | .By_value chunk =>
          if type_is_volatile ty then
            do_volatile_store ge w chunk m b ofs v
          else do
            let m' ← Mem.storev chunk m (.Vptr b ofs) v
            some (w, E0, m', v)
      | .By_copy =>
          match v with
          | .Vptr b' ofs' =>
              match check_assign_copy ge ty b ofs b' ofs' with
              | isTrue _ => do
                  let bytes ← Mem.loadbytes m b' (POfs.unsigned ofs')
                    (sizeof ge.genv_cenv ty)
                  let m' ← Mem.storebytes m b (POfs.unsigned ofs) bytes
                  some (w, E0, m', v)
              | isFalse _ => none
          | _ => none
      | .By_reference | .By_nothing => none
  | .Bits sz sg pos width =>
      if 0 ≤ pos ∧ 0 < width ∧ width ≤ bitsize_intsize sz ∧
          pos + width ≤ bitsize_carrier sz then
        match ty, v, Mem.loadv (chunk_for_carrier sz) m (.Vptr b ofs) with
        | .Tint sz₁ sg₁ _, .Vint n, some (.Vint c) =>
            if sz₁ = sz ∧
                sg₁ = (if width < bitsize_intsize sz then .Signed else sg) then do
              let m' ← Mem.storev (chunk_for_carrier sz) m (.Vptr b ofs)
                (.Vint (bitfield_insert (first_bit sz pos width) width c n))
              some (w, E0, m', .Vint (bitfield_normalize sz sg width n))
            else none
        | _, _, _ => none
      else none

theorem do_deref_loc_sound {w : World} {ty : Ctypes.type} {m : Mem}
    {b : Block} {ofs : Ptrofs} {bf : bitfield} {w' : World}
    {t : Trace} {v : Val}
    (h : do_deref_loc ge w ty m b ofs bf = some (w', t, v)) :
    deref_loc ge ty m b ofs bf t v ∧ PossibleTrace w t w' := by
  cases bf with
  | Full =>
      cases hmode : access_mode ty with
      | By_nothing => simp [do_deref_loc, hmode] at h
      | By_reference =>
          simp [do_deref_loc, hmode] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          exact ⟨.deref_loc_reference (by assumption), .possible_trace_nil w⟩
      | By_copy =>
          simp [do_deref_loc, hmode] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          exact ⟨.deref_loc_copy (by assumption), .possible_trace_nil w⟩
      | By_value chunk =>
          cases hvol : type_is_volatile ty with
          | false =>
              cases hload : Mem.loadv chunk m (.Vptr b ofs) with
              | none => simp [do_deref_loc, hmode, hvol, hload] at h
              | some v₀ =>
                  simp [do_deref_loc, hmode, hvol, hload] at h
                  rcases h with ⟨rfl, rfl, rfl⟩
                  exact ⟨.deref_loc_value chunk v₀ hmode hvol hload,
                    .possible_trace_nil w⟩
          | true =>
              have h' : do_volatile_load ge w chunk m b ofs =
                  some (w', t, v) := by
                simpa [do_deref_loc, hmode, hvol] using h
              have hv := do_volatile_load_sound ge h'
              exact ⟨.deref_loc_volatile chunk t v hmode hvol hv.1, hv.2⟩
  | Bits sz sg pos width =>
      let cond := 0 ≤ pos ∧ 0 < width ∧ width ≤ bitsize_intsize sz ∧
        pos + width ≤ bitsize_carrier sz
      by_cases hc : cond
      · cases ty with
        | Tint sz₁ sg₁ a =>
            let eqcond := sz₁ = sz ∧
              sg₁ = (if width < bitsize_intsize sz then .Signed else sg)
            by_cases heq : eqcond
            · obtain ⟨rfl, hsg⟩ := heq
              cases hload : Mem.loadv (chunk_for_carrier sz₁) m (.Vptr b ofs) with
              | none => simp [do_deref_loc, cond, hc, hsg, hload] at h
              | some loaded =>
                  cases loaded with
                  | Vint c =>
                      simp [do_deref_loc, cond, hc, hsg, hload] at h
                      rcases h with ⟨rfl, rfl, rfl⟩
                      have hbf : load_bitfield (.Tint sz₁ sg₁ a) sz₁ sg pos width
                          m (.Vptr b ofs)
                          (.Vint (bitfield_extract sz₁ sg pos width c)) := by
                        exact .load_bitfield_intro sz₁ sg₁ a sg pos width m
                          (.Vptr b ofs) c hc.1 ⟨hc.2.1, hc.2.2.1⟩
                          hc.2.2.2 hsg hload
                      exact ⟨.deref_loc_bitfield sz₁ sg pos width _ hbf,
                        .possible_trace_nil w⟩
                  | _ =>
                      simp [do_deref_loc, cond, hc, hsg, hload] at h
            · simp [do_deref_loc, cond, hc, eqcond, heq] at h
        | _ => simp [do_deref_loc, cond, hc] at h
      · simp [do_deref_loc, cond, hc] at h

theorem do_deref_loc_complete {w : World} {ty : Ctypes.type} {m : Mem}
    {b : Block} {ofs : Ptrofs} {bf : bitfield} {w' : World}
    {t : Trace} {v : Val} (hderef : deref_loc ge ty m b ofs bf t v)
    (htrace : PossibleTrace w t w') :
    do_deref_loc ge w ty m b ofs bf = some (w', t, v) := by
  cases hderef with
  | deref_loc_value chunk v hmode hvol hload =>
      cases htrace
      simp [do_deref_loc, hmode, hvol, hload]
  | deref_loc_volatile chunk t v hmode hvol hload =>
      have h := do_volatile_load_complete ge hload htrace
      simpa [do_deref_loc, hmode, hvol] using h
  | deref_loc_reference hmode =>
      cases htrace
      simp [do_deref_loc, hmode]
  | deref_loc_copy hmode =>
      cases htrace
      simp [do_deref_loc, hmode]
  | deref_loc_bitfield sz sg pos width v hbf =>
      cases htrace
      cases hbf
      simp_all [do_deref_loc]

theorem do_assign_loc_sound {w : World} {ty : Ctypes.type} {m : Mem}
    {b : Block} {ofs : Ptrofs} {bf : bitfield} {v : Val} {w' : World}
    {t : Trace} {m' : Mem} {v' : Val}
    (h : do_assign_loc ge w ty m b ofs bf v = some (w', t, m', v')) :
    assign_loc ge ty m b ofs bf v t m' v' ∧ PossibleTrace w t w' := by
  cases bf with
  | Full =>
      cases hmode : access_mode ty with
      | By_nothing => simp [do_assign_loc, hmode] at h
      | By_reference => simp [do_assign_loc, hmode] at h
      | By_value chunk =>
          cases hvol : type_is_volatile ty with
          | false =>
              cases hstore : Mem.storev chunk m (.Vptr b ofs) v with
              | none => simp [do_assign_loc, hmode, hvol, hstore] at h
              | some m₀ =>
                  simp [do_assign_loc, hmode, hvol, hstore] at h
                  rcases h with ⟨rfl, rfl, rfl, rfl⟩
                  exact ⟨.assign_loc_value v chunk m₀ hmode hvol hstore,
                    .possible_trace_nil w⟩
          | true =>
              have h' : do_volatile_store ge w chunk m b ofs v =
                  some (w', t, m', v') := by
                simpa [do_assign_loc, hmode, hvol] using h
              rcases do_volatile_store_sound ge h' with ⟨hstore, htrace, hv⟩
              subst v'
              exact ⟨.assign_loc_volatile v chunk t m' hmode hvol hstore,
                htrace⟩
      | By_copy =>
          cases v with
          | Vptr b' ofs' =>
              cases hc : check_assign_copy ge ty b ofs b' ofs' with
              | isFalse hn => simp [do_assign_loc, hmode, hc] at h
              | isTrue hok =>
                  cases hload : Mem.loadbytes m b' (POfs.unsigned ofs')
                      (sizeof ge.genv_cenv ty) with
                  | none => simp [do_assign_loc, hmode, hc, hload] at h
                  | some bytes =>
                      cases hstore : Mem.storebytes m b (POfs.unsigned ofs) bytes with
                      | none =>
                          simp [do_assign_loc, hmode, hc, hload, hstore] at h
                      | some m₀ =>
                          simp [do_assign_loc, hmode, hc, hload, hstore] at h
                          rcases h with ⟨rfl, rfl, rfl, rfl⟩
                          exact ⟨.assign_loc_copy b' ofs' bytes m₀ hmode
                              hok.1 hok.2.1 hok.2.2 hload hstore,
                            .possible_trace_nil w⟩
          | _ => simp [do_assign_loc, hmode] at h
  | Bits sz sg pos width =>
      let cond := 0 ≤ pos ∧ 0 < width ∧ width ≤ bitsize_intsize sz ∧
        pos + width ≤ bitsize_carrier sz
      by_cases hc : cond
      · cases ty with
        | Tint sz₁ sg₁ a =>
            cases v with
            | Vint n =>
                cases hload : Mem.loadv (chunk_for_carrier sz) m (.Vptr b ofs) with
                | none => simp [do_assign_loc, cond, hc, hload] at h
                | some loaded =>
                    cases loaded with
                    | Vint c =>
                        let eqcond := sz₁ = sz ∧
                          sg₁ = (if width < bitsize_intsize sz then .Signed else sg)
                        by_cases heq : eqcond
                        · obtain ⟨rfl, hsg⟩ := heq
                          cases hstore : Mem.storev (chunk_for_carrier sz₁) m
                              (.Vptr b ofs)
                              (.Vint (bitfield_insert
                                (first_bit sz₁ pos width) width c n)) with
                          | none =>
                              simp [do_assign_loc, cond, hc, hload, hsg,
                                hstore] at h
                          | some m₀ =>
                              simp [do_assign_loc, cond, hc, hload, hsg,
                                hstore] at h
                              rcases h with ⟨rfl, rfl, rfl, rfl⟩
                              have hbf : store_bitfield (.Tint sz₁ sg₁ a)
                                  sz₁ sg pos width m (.Vptr b ofs) (.Vint n) m₀
                                  (.Vint (bitfield_normalize sz₁ sg width n)) := by
                                exact .store_bitfield_intro sz₁ sg₁ a sg pos width
                                  m (.Vptr b ofs) c n m₀ hc.1
                                  ⟨hc.2.1, hc.2.2.1⟩ hc.2.2.2 hsg hload hstore
                              exact ⟨.assign_loc_bitfield sz₁ sg pos width
                                  (.Vint n) m₀ _ hbf, .possible_trace_nil w⟩
                        · simp [do_assign_loc, cond, hc, hload, eqcond, heq] at h
                    | _ => simp [do_assign_loc, cond, hc, hload] at h
            | _ => simp [do_assign_loc, cond, hc] at h
        | _ => simp [do_assign_loc, cond, hc] at h
      · simp [do_assign_loc, cond, hc] at h

theorem do_assign_loc_complete {w : World} {ty : Ctypes.type} {m : Mem}
    {b : Block} {ofs : Ptrofs} {bf : bitfield} {v : Val} {w' : World}
    {t : Trace} {m' : Mem} {v' : Val}
    (hassign : assign_loc ge ty m b ofs bf v t m' v')
    (htrace : PossibleTrace w t w') :
    do_assign_loc ge w ty m b ofs bf v = some (w', t, m', v') := by
  cases hassign with
  | assign_loc_value v chunk m' hmode hvol hstore =>
      cases htrace
      simp [do_assign_loc, hmode, hvol, hstore]
  | assign_loc_volatile v chunk t m' hmode hvol hstore =>
      have h := do_volatile_store_complete ge hstore htrace
      simpa [do_assign_loc, hmode, hvol] using h
  | assign_loc_copy b' ofs' bytes m' hmode hsrc hdst hsep hload hstore =>
      cases hc : check_assign_copy ge ty b ofs b' ofs' with
      | isFalse hn => exact False.elim (hn ⟨hsrc, hdst, hsep⟩)
      | isTrue _ =>
          cases htrace
          simp [do_assign_loc, hmode, hc, hload, hstore]
  | assign_loc_bitfield sz sg pos width v m' v' hbf =>
      cases htrace
      cases hbf
      rename_i sg₁ a c n hpos hwidth hfit hsg hload hstore
      have hstore' : Mem.storev (chunk_for_carrier sz) m (.Vptr b ofs)
          (.Vint (bitfield_insert (first_bit sz pos width) width c n)) =
          some m' := by
        exact hstore
      simp [do_assign_loc, hpos, hwidth.1, hwidth.2, hfit, hsg,
        hload, hstore']

/-! ### External calls -/

abbrev ExternalRunner := String → Signature → Senv.T → World →
  List Val → Mem → Option (World × Trace × Val × Mem)

def do_ef_volatile_load (chunk : MemoryChunk) (w : World)
    (vargs : List Val) (m : Mem) : Option (World × Trace × Val × Mem) :=
  match vargs with
  | [.Vptr b ofs] => do
      let (w', t, v) ← do_volatile_load ge w chunk m b ofs
      some (w', t, v, m)
  | _ => none

def do_ef_volatile_store (chunk : MemoryChunk) (w : World)
    (vargs : List Val) (m : Mem) : Option (World × Trace × Val × Mem) :=
  match vargs with
  | [.Vptr b ofs, v] => do
      let (w', t, m', _) ← do_volatile_store ge w chunk m b ofs v
      some (w', t, Vundef, m')
  | _ => none

def do_ef_volatile_load_global (chunk : MemoryChunk) (id : Ident)
    (ofs : Ptrofs) (w : World) (vargs : List Val) (m : Mem) :
    Option (World × Trace × Val × Mem) := do
  let b ← Genv.find_symbol ge.genv_genv id
  do_ef_volatile_load ge chunk w (.Vptr b ofs :: vargs) m

def do_ef_volatile_store_global (chunk : MemoryChunk) (id : Ident)
    (ofs : Ptrofs) (w : World) (vargs : List Val) (m : Mem) :
    Option (World × Trace × Val × Mem) := do
  let b ← Genv.find_symbol ge.genv_genv id
  do_ef_volatile_store ge chunk w (.Vptr b ofs :: vargs) m

def do_alloc_size : Val → Option Ptrofs
  | .Vint n => if Archi.ptr64 then none else some (POfs.of_int n)
  | .Vlong n => if Archi.ptr64 then some (POfs.of_int64 n) else none
  | _ => none

def do_ef_malloc (w : World) (vargs : List Val) (m : Mem) :
    Option (World × Trace × Val × Mem) :=
  match vargs with
  | [v] => do
      let sz ← do_alloc_size v
      let (m', b) := Mem.alloc m (-(size_chunk Mptr)) (POfs.unsigned sz)
      let m'' ← Mem.store Mptr m' b (-(size_chunk Mptr)) v
      some (w, E0, .Vptr b POfs.zero, m'')
  | _ => none

def do_ef_free (w : World) (vargs : List Val) (m : Mem) :
    Option (World × Trace × Val × Mem) :=
  match vargs with
  | [.Vptr b lo] => do
      let vsz ← Mem.load Mptr m b (POfs.unsigned lo - size_chunk Mptr)
      let sz ← do_alloc_size vsz
      let m' ← Mem.free m b (POfs.unsigned lo - size_chunk Mptr)
        (POfs.unsigned lo + POfs.unsigned sz)
      some (w, E0, Vundef, m')
  | [.Vint n] =>
      if n = I32.zero ∧ Archi.ptr64 = false then
        some (w, E0, Vundef, m)
      else none
  | [.Vlong n] =>
      if n = I64.zero ∧ Archi.ptr64 = true then
        some (w, E0, Vundef, m)
      else none
  | _ => none

def memcpy_args_ok (sz al : Int) (bdst : Block) (odst : Int)
    (bsrc : Block) (osrc : Int) : Prop :=
  (al = 1 ∨ al = 2 ∨ al = 4 ∨ al = 8) ∧
  0 ≤ sz ∧ al ∣ sz ∧
  (0 < sz → al ∣ osrc) ∧
  (0 < sz → al ∣ odst) ∧
  (bsrc ≠ bdst ∨ osrc = odst ∨ osrc + sz ≤ odst ∨ odst + sz ≤ osrc)

def check_memcpy_args (sz al : Int) (bdst : Block) (odst : Int)
    (bsrc : Block) (osrc : Int) :
    Decidable (memcpy_args_ok sz al bdst odst bsrc osrc) := by
  let decImpDvd (x : Int) : Decidable (0 < sz → al ∣ x) :=
    if hp : 0 < sz then
      match Int.decidableDvd al x with
      | isTrue hd => isTrue (fun _ => hd)
      | isFalse hd => isFalse (fun hi => hd (hi hp))
    else isTrue (fun hpos => False.elim (hp hpos))
  exact match (inferInstance : Decidable
      (al = 1 ∨ al = 2 ∨ al = 4 ∨ al = 8)) with
  | isFalse h => isFalse (fun hall => h hall.1)
  | isTrue h₁ =>
      match (inferInstance : Decidable (0 ≤ sz)) with
      | isFalse h => isFalse (fun hall => h hall.2.1)
      | isTrue h₂ =>
          match Int.decidableDvd al sz with
          | isFalse h => isFalse (fun hall => h hall.2.2.1)
          | isTrue h₃ =>
              match decImpDvd osrc with
              | isFalse h => isFalse (fun hall => h hall.2.2.2.1)
              | isTrue h₄ =>
                  match decImpDvd odst with
                  | isFalse h => isFalse (fun hall => h hall.2.2.2.2.1)
                  | isTrue h₅ =>
                      match (inferInstance : Decidable
                        (bsrc ≠ bdst ∨ osrc = odst ∨ osrc + sz ≤ odst ∨
                          odst + sz ≤ osrc)) with
                      | isFalse h => isFalse (fun hall => h hall.2.2.2.2.2)
                      | isTrue h₆ => isTrue ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩

def do_ef_memcpy (sz al : Int) (w : World) (vargs : List Val) (m : Mem) :
    Option (World × Trace × Val × Mem) :=
  match vargs with
  | [.Vptr bdst odst, .Vptr bsrc osrc] =>
      match check_memcpy_args sz al bdst (POfs.unsigned odst)
          bsrc (POfs.unsigned osrc) with
      | isTrue _ => do
          let bytes ← Mem.loadbytes m bsrc (POfs.unsigned osrc) sz
          let m' ← Mem.storebytes m bdst (POfs.unsigned odst) bytes
          some (w, E0, Vundef, m')
      | isFalse _ => none
  | _ => none

def do_ef_annot (text : String) (targs : List Typ) (w : World)
    (vargs : List Val) (m : Mem) : Option (World × Trace × Val × Mem) := do
  let args ← list_eventval_of_val ge vargs targs
  some (w, [.Event_annot text args], Vundef, m)

def do_ef_annot_val (text : String) (targ : Typ) (w : World)
    (vargs : List Val) (m : Mem) : Option (World × Trace × Val × Mem) :=
  match vargs with
  | [varg] => do
      let arg ← eventval_of_val ge varg targ
      some (w, [.Event_annot text [arg]], varg, m)
  | _ => none

def do_ef_debug (_kind : Pos) (_text : Ident) (_targs : List Typ)
    (w : World) (_vargs : List Val) (m : Mem) :
    Option (World × Trace × Val × Mem) :=
  some (w, E0, Vundef, m)

variable [ExternalCalls]

def do_builtin_or_external (do_external_function : ExternalRunner)
    (name : String) (sg : Signature) (w : World) (vargs : List Val) (m : Mem) :
    Option (World × Trace × Val × Mem) :=
  match lookup_builtin_function name sg with
  | some bf =>
      match builtin_function_sem bf vargs with
      | some v => some (w, E0, v, m)
      | none => none
  | none => do_external_function name sg ge w vargs m

def do_external (do_external_function do_inline_assembly : ExternalRunner)
    (ef : ExternalFunction) :
    World → List Val → Mem → Option (World × Trace × Val × Mem) :=
  match ef with
  | .EF_external name sg => do_external_function name sg ge
  | .EF_builtin name sg => do_builtin_or_external ge do_external_function name sg
  | .EF_runtime name sg => do_builtin_or_external ge do_external_function name sg
  | .EF_vload chunk => do_ef_volatile_load ge chunk
  | .EF_vstore chunk => do_ef_volatile_store ge chunk
  | .EF_malloc => do_ef_malloc
  | .EF_free => do_ef_free
  | .EF_memcpy sz al => do_ef_memcpy sz al
  | .EF_annot _ text targs => do_ef_annot ge text targs
  | .EF_annot_val _ text targ => do_ef_annot_val ge text targ
  | .EF_inline_asm text sg _ => do_inline_assembly text sg ge
  | .EF_debug kind text targs => do_ef_debug kind text targs

omit [ExternalCalls] in
private theorem do_alloc_size_sound {v : Val} {sz : Ptrofs}
    (h : do_alloc_size v = some sz) : v = Vptrofs sz := by
  cases v <;> simp [do_alloc_size, Archi.ptr64, Vptrofs,
    POfs.of_int64_eq, POfs.to_int64_eq] at h ⊢
  assumption

omit [ExternalCalls] in
private theorem do_alloc_size_complete (sz : Ptrofs) :
    do_alloc_size (Vptrofs sz) = some sz := by
  simp [do_alloc_size, Archi.ptr64, Vptrofs,
    POfs.of_int64_eq, POfs.to_int64_eq]

theorem do_ef_external_sound
    (do_external_function do_inline_assembly : ExternalRunner)
    (do_external_function_sound : ∀ id sg se vargs m t vres m' w w',
      do_external_function id sg se w vargs m = some (w', t, vres, m') →
      ExternalCalls.external_functions_sem id sg se vargs m t vres m' ∧
        PossibleTrace w t w')
    (do_inline_assembly_sound : ∀ text sg se vargs m t vres m' w w',
      do_inline_assembly text sg se w vargs m = some (w', t, vres, m') →
      ExternalCalls.inline_assembly_sem text sg se vargs m t vres m' ∧
        PossibleTrace w t w')
    {ef : ExternalFunction} {w : World} {vargs : List Val} {m : Mem}
    {w' : World} {t : Trace} {vres : Val} {m' : Mem}
    (h : do_external ge do_external_function do_inline_assembly ef w vargs m =
      some (w', t, vres, m')) :
    external_call ef ge vargs m t vres m' ∧ PossibleTrace w t w' := by
  cases ef with
  | EF_external name sg =>
      exact do_external_function_sound name sg ge vargs m t vres m' w w' h
  | EF_builtin name sg =>
      cases hlk : lookup_builtin_function name sg with
      | none =>
          have hr := do_external_function_sound name sg ge vargs m t vres m'
            w w' (by simpa [do_external, do_builtin_or_external, hlk] using h)
          simpa [external_call, builtin_or_external_sem, hlk] using hr
      | some bf =>
          cases hsem : builtin_function_sem bf vargs with
          | none => simp [do_external, do_builtin_or_external, hlk, hsem] at h
          | some v =>
              simp [do_external, do_builtin_or_external, hlk, hsem] at h
              rcases h with ⟨rfl, rfl, rfl, rfl⟩
              exact ⟨by
                  simp only [external_call, builtin_or_external_sem, hlk]
                  exact .intro vargs v m hsem,
                .possible_trace_nil w⟩
  | EF_runtime name sg =>
      cases hlk : lookup_builtin_function name sg with
      | none =>
          have hr := do_external_function_sound name sg ge vargs m t vres m'
            w w' (by simpa [do_external, do_builtin_or_external, hlk] using h)
          simpa [external_call, builtin_or_external_sem, hlk] using hr
      | some bf =>
          cases hsem : builtin_function_sem bf vargs with
          | none => simp [do_external, do_builtin_or_external, hlk, hsem] at h
          | some v =>
              simp [do_external, do_builtin_or_external, hlk, hsem] at h
              rcases h with ⟨rfl, rfl, rfl, rfl⟩
              exact ⟨by
                  simp only [external_call, builtin_or_external_sem, hlk]
                  exact .intro vargs v m hsem,
                .possible_trace_nil w⟩
  | EF_vload chunk =>
      cases vargs with
      | nil => simp [do_external, do_ef_volatile_load] at h
      | cons a rest =>
          cases a with
          | Vptr b ofs =>
              cases rest with
              | nil =>
                  cases hv : do_volatile_load ge w chunk m b ofs with
                  | none => simp [do_external, do_ef_volatile_load, hv] at h
                  | some p =>
                      rcases p with ⟨w₀, t₀, v₀⟩
                      simp [do_external, do_ef_volatile_load, hv] at h
                      rcases h with ⟨rfl, rfl, rfl, rfl⟩
                      rcases do_volatile_load_sound ge hv with ⟨hload, htrace⟩
                      exact ⟨.intro b ofs m t₀ v₀ hload, htrace⟩
              | cons _ _ => simp [do_external, do_ef_volatile_load] at h
          | _ => simp [do_external, do_ef_volatile_load] at h
  | EF_vstore chunk =>
      cases vargs with
      | nil => simp [do_external, do_ef_volatile_store] at h
      | cons a rest =>
          cases a with
          | Vptr b ofs =>
              cases rest with
              | nil => simp [do_external, do_ef_volatile_store] at h
              | cons v tail =>
                  cases tail with
                  | cons _ _ => simp [do_external, do_ef_volatile_store] at h
                  | nil =>
                      cases hv : do_volatile_store ge w chunk m b ofs v with
                      | none => simp [do_external, do_ef_volatile_store, hv] at h
                      | some p =>
                          rcases p with ⟨w₀, t₀, m₀, v₀⟩
                          simp [do_external, do_ef_volatile_store, hv] at h
                          rcases h with ⟨rfl, rfl, rfl, rfl⟩
                          rcases do_volatile_store_sound ge hv with
                            ⟨hstore, htrace, _⟩
                          exact ⟨.intro b ofs m v t₀ m₀ hstore, htrace⟩
          | _ => simp [do_external, do_ef_volatile_store] at h
  | EF_malloc =>
      cases vargs with
      | nil => simp [do_external, do_ef_malloc] at h
      | cons v tail =>
          cases tail with
          | cons _ _ => simp [do_external, do_ef_malloc] at h
          | nil =>
              cases hs : do_alloc_size v with
              | none => simp [do_external, do_ef_malloc, hs] at h
              | some sz =>
                  cases ha : Mem.alloc m (-(size_chunk Mptr))
                      (POfs.unsigned sz) with
                  | mk m₁ b =>
                      cases hst : Mem.store Mptr m₁ b (-(size_chunk Mptr)) v with
                      | none => simp [do_external, do_ef_malloc, hs, ha, hst] at h
                      | some m₂ =>
                          simp [do_external, do_ef_malloc, hs, ha, hst] at h
                          rcases h with ⟨rfl, rfl, rfl, rfl⟩
                          have hv := do_alloc_size_sound hs
                          subst v
                          exact ⟨.intro sz m m₁ b m₂ ha hst,
                            .possible_trace_nil w⟩
  | EF_free =>
      cases vargs with
      | nil => simp [do_external, do_ef_free] at h
      | cons v tail =>
          cases tail with
          | cons _ _ => simp [do_external, do_ef_free] at h
          | nil =>
              cases v with
              | Vptr b lo =>
                  cases hl : Mem.load Mptr m b
                      (POfs.unsigned lo - size_chunk Mptr) with
                  | none => simp [do_external, do_ef_free, hl] at h
                  | some vsz =>
                      cases hs : do_alloc_size vsz with
                      | none => simp [do_external, do_ef_free, hl, hs] at h
                      | some sz =>
                          cases hf : Mem.free m b
                              (POfs.unsigned lo - size_chunk Mptr)
                              (POfs.unsigned lo + POfs.unsigned sz) with
                          | none => simp [do_external, do_ef_free, hl, hs, hf] at h
                          | some m₀ =>
                              simp [do_external, do_ef_free, hl, hs, hf] at h
                              rcases h with ⟨rfl, rfl, rfl, rfl⟩
                              have hv := do_alloc_size_sound hs
                              subst vsz
                              exact ⟨.ptr b lo sz m m₀ hl hf,
                                .possible_trace_nil w⟩
              | Vlong n =>
                  simp [do_external, do_ef_free, Archi.ptr64] at h
                  rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
                  exact ⟨by simpa [external_call, Vnullptr, Archi.ptr64] using
                      (ExtcallFreeSem.null (_ge := (ge : Senv.T)) m),
                    .possible_trace_nil w⟩
              | _ => simp [do_external, do_ef_free, Archi.ptr64] at h
  | EF_memcpy sz al =>
      cases vargs with
      | nil => simp [do_external, do_ef_memcpy] at h
      | cons dst rest =>
          cases dst with
          | Vptr bdst odst =>
              cases rest with
              | nil => simp [do_external, do_ef_memcpy] at h
              | cons src tail =>
                  cases src with
                  | Vptr bsrc osrc =>
                      cases tail with
                      | cons _ _ => simp [do_external, do_ef_memcpy] at h
                      | nil =>
                          cases hc : check_memcpy_args sz al bdst
                              (POfs.unsigned odst) bsrc (POfs.unsigned osrc) with
                          | isFalse _ => simp [do_external, do_ef_memcpy, hc] at h
                          | isTrue hok =>
                              cases hl : Mem.loadbytes m bsrc
                                  (POfs.unsigned osrc) sz with
                              | none =>
                                  simp [do_external, do_ef_memcpy, hc, hl] at h
                              | some bytes =>
                                  cases hs : Mem.storebytes m bdst
                                      (POfs.unsigned odst) bytes with
                                  | none =>
                                      simp [do_external, do_ef_memcpy, hc, hl,
                                        hs] at h
                                  | some m₀ =>
                                      simp [do_external, do_ef_memcpy, hc, hl,
                                        hs] at h
                                      rcases h with ⟨rfl, rfl, rfl, rfl⟩
                                      exact ⟨.intro bdst odst bsrc osrc m bytes m₀
                                          hok.1 hok.2.1 hok.2.2.1 hok.2.2.2.1
                                          hok.2.2.2.2.1 hok.2.2.2.2.2 hl hs,
                                        .possible_trace_nil w⟩
                  | _ => simp [do_external, do_ef_memcpy] at h
          | _ => simp [do_external, do_ef_memcpy] at h
  | EF_annot kind text targs =>
      cases ha : list_eventval_of_val ge vargs targs with
      | none => simp [do_external, do_ef_annot, ha] at h
      | some args =>
          simp [do_external, do_ef_annot, ha] at h
          rcases h with ⟨rfl, rfl, rfl, rfl⟩
          exact ⟨.intro vargs m args (list_eventval_of_val_sound ge ha),
            .possible_trace_cons (.possible_event_annot w text args)
              (.possible_trace_nil w)⟩
  | EF_annot_val kind text targ =>
      cases vargs with
      | nil => simp [do_external, do_ef_annot_val] at h
      | cons varg tail =>
          cases tail with
          | cons _ _ => simp [do_external, do_ef_annot_val] at h
          | nil =>
              cases ha : eventval_of_val ge varg targ with
              | none => simp [do_external, do_ef_annot_val, ha] at h
              | some arg =>
                  simp [do_external, do_ef_annot_val, ha] at h
                  rcases h with ⟨rfl, rfl, rfl, rfl⟩
                  exact ⟨.intro varg m arg (eventval_of_val_sound ge ha),
                    .possible_trace_cons (.possible_event_annot w text [arg])
                      (.possible_trace_nil w)⟩
  | EF_inline_asm text sg clobbers =>
      exact do_inline_assembly_sound text sg ge vargs m t vres m' w w' h
  | EF_debug kind text targs =>
      simp [do_external, do_ef_debug] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨.intro vargs m, .possible_trace_nil w⟩

theorem do_ef_external_complete
    (do_external_function do_inline_assembly : ExternalRunner)
    (do_external_function_complete : ∀ id sg se vargs m t vres m' w w',
      ExternalCalls.external_functions_sem id sg se vargs m t vres m' →
      PossibleTrace w t w' →
      do_external_function id sg se w vargs m = some (w', t, vres, m'))
    (do_inline_assembly_complete : ∀ text sg se vargs m t vres m' w w',
      ExternalCalls.inline_assembly_sem text sg se vargs m t vres m' →
      PossibleTrace w t w' →
      do_inline_assembly text sg se w vargs m = some (w', t, vres, m'))
    {ef : ExternalFunction} {w : World} {vargs : List Val} {m : Mem}
    {w' : World} {t : Trace} {vres : Val} {m' : Mem}
    (hcall : external_call ef ge vargs m t vres m')
    (htrace : PossibleTrace w t w') :
    do_external ge do_external_function do_inline_assembly ef w vargs m =
      some (w', t, vres, m') := by
  cases ef with
  | EF_external name sg =>
      exact do_external_function_complete name sg ge vargs m t vres m'
        w w' hcall htrace
  | EF_builtin name sg =>
      cases hlk : lookup_builtin_function name sg with
      | none =>
          have hr := do_external_function_complete name sg ge vargs m t vres m'
            w w' (by simpa [external_call, builtin_or_external_sem, hlk] using hcall)
            htrace
          simpa [do_external, do_builtin_or_external, hlk] using hr
      | some bf =>
          simp only [external_call, builtin_or_external_sem, hlk] at hcall
          cases hcall
          cases htrace
          simp_all [do_external, do_builtin_or_external]
  | EF_runtime name sg =>
      cases hlk : lookup_builtin_function name sg with
      | none =>
          have hr := do_external_function_complete name sg ge vargs m t vres m'
            w w' (by simpa [external_call, builtin_or_external_sem, hlk] using hcall)
            htrace
          simpa [do_external, do_builtin_or_external, hlk] using hr
      | some bf =>
          simp only [external_call, builtin_or_external_sem, hlk] at hcall
          cases hcall
          cases htrace
          simp_all [do_external, do_builtin_or_external]
  | EF_vload chunk =>
      change VolatileLoadSem chunk ge vargs m t vres m' at hcall
      cases hcall with
      | intro b ofs m t v hload =>
          have hr := do_volatile_load_complete ge hload htrace
          simp [do_external, do_ef_volatile_load, hr]
  | EF_vstore chunk =>
      change VolatileStoreSem chunk ge vargs m t vres m' at hcall
      cases hcall with
      | intro b ofs m v t m' hstore =>
          have hr := do_volatile_store_complete ge hstore htrace
          simp [do_external, do_ef_volatile_store, hr]
  | EF_malloc =>
      change ExtcallMallocSem ge vargs m t vres m' at hcall
      cases hcall with
      | intro sz m m₁ b m₂ ha hs =>
          cases htrace
          simp [do_external, do_ef_malloc, do_alloc_size_complete sz, ha, hs]
  | EF_free =>
      change ExtcallFreeSem ge vargs m t vres m' at hcall
      cases hcall with
      | ptr b lo sz m m' hl hf =>
          cases htrace
          simp [do_external, do_ef_free, hl, do_alloc_size_complete sz, hf]
      | null m =>
          cases htrace
          simp [do_external, do_ef_free, Vnullptr, Archi.ptr64]
  | EF_memcpy sz al =>
      change ExtcallMemcpySem sz al ge vargs m t vres m' at hcall
      cases hcall with
      | intro bdst odst bsrc osrc m bytes m' hal hsz halSz hsrc hdst hsep hl hs =>
          cases hc : check_memcpy_args sz al bdst (POfs.unsigned odst)
              bsrc (POfs.unsigned osrc) with
          | isFalse hn =>
              exact False.elim (hn ⟨hal, hsz, halSz, hsrc, hdst, hsep⟩)
          | isTrue _ =>
              cases htrace
              simp [do_external, do_ef_memcpy, hc, hl, hs]
  | EF_annot kind text targs =>
      change ExtcallAnnotSem text targs ge vargs m t vres m' at hcall
      cases hcall with
      | intro args hmatch =>
          cases htrace with
          | possible_trace_cons he htail =>
              cases he
              cases htail
              simp [do_external, do_ef_annot,
                list_eventval_of_val_complete ge hmatch]
  | EF_annot_val kind text targ =>
      change ExtcallAnnotValSem text targ ge vargs m t vres m' at hcall
      cases hcall
      rename_i arg hmatch
      cases htrace with
      | possible_trace_cons he htail =>
          cases he
          cases htail
          simp [do_external, do_ef_annot_val,
            eventval_of_val_complete ge hmatch]
  | EF_inline_asm text sg clobbers =>
      exact do_inline_assembly_complete text sg ge vargs m t vres m'
        w w' hcall htrace
  | EF_debug kind text targs =>
      change ExtcallDebugSem ge vargs m t vres m' at hcall
      cases hcall
      cases htrace
      rfl

end EXEC

/-! ## Reduction of expressions -/

inductive reduction : Type where
  | Lred (rule : String) (l' : expr) (m' : Mem)
  | Rred (rule : String) (r' : expr) (m' : Mem) (t : Trace)
  | Callred (rule : String) (fd : fundef) (args : List Val)
      (tyres : Ctypes.type) (m' : Mem)
  | Stuckred

section EXPRS

variable (ge : Csem.genv)
variable [ExternalCalls]
variable (do_external_function do_inline_assembly : ExternalRunner)
variable (do_external_function_sound : ∀ id sg se vargs m t vres m' w w',
  do_external_function id sg se w vargs m = some (w', t, vres, m') →
  ExternalCalls.external_functions_sem id sg se vargs m t vres m' ∧
    PossibleTrace w t w')
variable (do_external_function_complete : ∀ id sg se vargs m t vres m' w w',
  ExternalCalls.external_functions_sem id sg se vargs m t vres m' →
  PossibleTrace w t w' →
  do_external_function id sg se w vargs m = some (w', t, vres, m'))
variable (do_inline_assembly_sound : ∀ text sg se vargs m t vres m' w w',
  do_inline_assembly text sg se w vargs m = some (w', t, vres, m') →
  ExternalCalls.inline_assembly_sem text sg se vargs m t vres m' ∧
    PossibleTrace w t w')
variable (do_inline_assembly_complete : ∀ text sg se vargs m t vres m' w w',
  ExternalCalls.inline_assembly_sem text sg se vargs m t vres m' →
  PossibleTrace w t w' →
  do_inline_assembly text sg se w vargs m = some (w', t, vres, m'))
variable (e : Csem.env)
variable (w : World)

def sem_cast_arguments : List (Val × Ctypes.type) → List Ctypes.type → Mem →
    Option (List Val)
  | [], [], _ => some []
  | (v₁, t₁) :: vtl, t₁' :: tl, m => do
      let v ← sem_cast v₁ t₁ t₁' m
      let vl ← sem_cast_arguments vtl tl m
      some (v :: vl)
  | _, _, _ => none

abbrev reducts (A : Type) := List ((expr → A) × reduction)

def topred (r : reduction) : reducts expr := [(id, r)]

def stuck : reducts expr := [(id, .Stuckred)]

def incontext {A B : Type} (ctx : A → B) (ll : reducts A) : reducts B :=
  ll.map fun z => (fun x => ctx (z.1 x), z.2)

def incontext2 {A₁ A₂ B : Type}
    (ctx₁ : A₁ → B) (ll₁ : reducts A₁)
    (ctx₂ : A₂ → B) (ll₂ : reducts A₂) : reducts B :=
  incontext ctx₁ ll₁ ++ incontext ctx₂ ll₂

private def option_or_stuck {A : Type} (x : Option A)
    (f : A → reducts expr) : reducts expr :=
  match x with
  | some a => f a
  | none => stuck

private def check_or_stuck (p : Prop) [Decidable p]
    (yes : reducts expr) : reducts expr :=
  if p then yes else stuck

mutual
  def step_expr (k : kind) (a : expr) (m : Mem) : reducts expr :=
    match k, a with
    | .LV, .Eloc .. => []
    | .LV, .Evar x ty =>
        match PTree.get x e with
        | some (b, ty') =>
            check_or_stuck (ty = ty')
              (topred (.Lred "red_var_local"
                (.Eloc b POfs.zero .Full ty) m))
        | none =>
            option_or_stuck (Genv.find_symbol ge.genv_genv x) fun b =>
              topred (.Lred "red_var_global"
                (.Eloc b POfs.zero .Full ty) m)
    | .LV, .Ederef r ty =>
        match is_val r with
        | some (.Vptr b ofs, _) =>
            topred (.Lred "red_deref" (.Eloc b ofs .Full ty) m)
        | some _ => stuck
        | none => incontext (fun x => .Ederef x ty)
            (step_expr .RV r m)
    | .LV, .Efield r f ty =>
        match is_val r with
        | some (.Vptr b ofs, ty') =>
            match ty' with
            | .Tstruct id _ =>
                option_or_stuck (PTree.get id ge.genv_cenv) fun co =>
                  match field_offset ge.genv_cenv f co.co_members with
                  | .error _ => stuck
                  | .ok (delta, bf) =>
                      topred (.Lred "red_field_struct"
                        (.Eloc b (POfs.add ofs (POfs.repr delta)) bf ty) m)
            | .Tunion id _ =>
                option_or_stuck (PTree.get id ge.genv_cenv) fun co =>
                  match union_field_offset ge.genv_cenv f co.co_members with
                  | .error _ => stuck
                  | .ok (delta, bf) =>
                      topred (.Lred "red_field_union"
                        (.Eloc b (POfs.add ofs (POfs.repr delta)) bf ty) m)
            | _ => stuck
        | some _ => stuck
        | none => incontext (fun x => .Efield x f ty)
            (step_expr .RV r m)
    | .RV, .Eval .. => []
    | .RV, .Evalof l ty =>
        match is_loc l with
        | some (b, ofs, bf, ty') =>
            check_or_stuck (ty = ty') <|
              option_or_stuck (do_deref_loc ge w ty m b ofs bf) fun result =>
                let (_, t, v) := result
                topred (.Rred "red_rvalof" (.Eval v ty) m t)
        | none => incontext (fun x => .Evalof x ty)
            (step_expr .LV l m)
    | .RV, .Eaddrof l ty =>
        match is_loc l with
        | some (b, ofs, .Full, _) =>
            topred (.Rred "red_addrof" (.Eval (.Vptr b ofs) ty) m E0)
        | some (_, _, .Bits .., _) => stuck
        | none => incontext (fun x => .Eaddrof x ty)
            (step_expr .LV l m)
    | .RV, .Eunop op r₁ ty =>
        match is_val r₁ with
        | some (v₁, ty₁) =>
            option_or_stuck (sem_unary_operation op v₁ ty₁ m) fun v =>
              topred (.Rred "red_unop" (.Eval v ty) m E0)
        | none => incontext (fun x => .Eunop op x ty)
            (step_expr .RV r₁ m)
    | .RV, .Ebinop op r₁ r₂ ty =>
        match is_val r₁, is_val r₂ with
        | some (v₁, ty₁), some (v₂, ty₂) =>
            option_or_stuck
              (sem_binary_operation ge.genv_cenv op v₁ ty₁ v₂ ty₂ m) fun v =>
                topred (.Rred "red_binop" (.Eval v ty) m E0)
        | _, _ =>
            incontext2 (fun x => .Ebinop op x r₂ ty)
              (step_expr .RV r₁ m)
              (fun x => .Ebinop op r₁ x ty)
              (step_expr .RV r₂ m)
    | .RV, .Ecast r₁ ty =>
        match is_val r₁ with
        | some (v₁, ty₁) =>
            option_or_stuck (sem_cast v₁ ty₁ ty m) fun v =>
              topred (.Rred "red_cast" (.Eval v ty) m E0)
        | none => incontext (fun x => .Ecast x ty)
            (step_expr .RV r₁ m)
    | .RV, .Eseqand r₁ r₂ ty =>
        match is_val r₁ with
        | some (v₁, ty₁) =>
            option_or_stuck (bool_val v₁ ty₁ m) fun b =>
              if b then
                topred (.Rred "red_seqand_true"
                  (.Eparen r₂ type_bool ty) m E0)
              else
                topred (.Rred "red_seqand_false"
                  (.Eval (.Vint I32.zero) ty) m E0)
        | none => incontext (fun x => .Eseqand x r₂ ty)
            (step_expr .RV r₁ m)
    | .RV, .Eseqor r₁ r₂ ty =>
        match is_val r₁ with
        | some (v₁, ty₁) =>
            option_or_stuck (bool_val v₁ ty₁ m) fun b =>
              if b then
                topred (.Rred "red_seqor_true"
                  (.Eval (.Vint I32.one) ty) m E0)
              else
                topred (.Rred "red_seqor_false"
                  (.Eparen r₂ type_bool ty) m E0)
        | none => incontext (fun x => .Eseqor x r₂ ty)
            (step_expr .RV r₁ m)
    | .RV, .Econdition r₁ r₂ r₃ ty =>
        match is_val r₁ with
        | some (v₁, ty₁) =>
            option_or_stuck (bool_val v₁ ty₁ m) fun b =>
              topred (.Rred "red_condition"
                (.Eparen (if b then r₂ else r₃) ty ty) m E0)
        | none => incontext (fun x => .Econdition x r₂ r₃ ty)
            (step_expr .RV r₁ m)
    | .RV, .Esizeof ty' ty =>
        topred (.Rred "red_sizeof"
          (.Eval (Vptrofs (POfs.repr (sizeof ge.genv_cenv ty'))) ty) m E0)
    | .RV, .Ealignof ty' ty =>
        topred (.Rred "red_alignof"
          (.Eval (Vptrofs (POfs.repr (alignof ge.genv_cenv ty'))) ty) m E0)
    | .RV, .Eassign l₁ r₂ ty =>
        match is_loc l₁, is_val r₂ with
        | some (b, ofs, bf, ty₁), some (v₂, ty₂) =>
            check_or_stuck (ty₁ = ty) <|
              option_or_stuck (sem_cast v₂ ty₂ ty₁ m) fun v =>
                option_or_stuck (do_assign_loc ge w ty₁ m b ofs bf v) fun result =>
                  let (_, t, m', v') := result
                  topred (.Rred "red_assign" (.Eval v' ty) m' t)
        | _, _ =>
            incontext2 (fun x => .Eassign x r₂ ty)
              (step_expr .LV l₁ m)
              (fun x => .Eassign l₁ x ty)
              (step_expr .RV r₂ m)
    | .RV, .Eassignop op l₁ r₂ tyres ty =>
        match is_loc l₁, is_val r₂ with
        | some (b, ofs, bf, ty₁), some (v₂, ty₂) =>
            check_or_stuck (ty₁ = ty) <|
              option_or_stuck (do_deref_loc ge w ty₁ m b ofs bf) fun result =>
                let (_, t, v₁) := result
                let r' := .Eassign (.Eloc b ofs bf ty₁)
                  (.Ebinop op (.Eval v₁ ty₁) (.Eval v₂ ty₂) tyres) ty₁
                topred (.Rred "red_assignop" r' m t)
        | _, _ =>
            incontext2 (fun x => .Eassignop op x r₂ tyres ty)
              (step_expr .LV l₁ m)
              (fun x => .Eassignop op l₁ x tyres ty)
              (step_expr .RV r₂ m)
    | .RV, .Epostincr id l ty =>
        match is_loc l with
        | some (b, ofs, bf, ty₁) =>
            check_or_stuck (ty₁ = ty) <|
              option_or_stuck (do_deref_loc ge w ty m b ofs bf) fun result =>
                let (_, t, v₁) := result
                let op := match id with | .Incr => .Oadd | .Decr => .Osub
                let r' := .Ecomma
                  (.Eassign (.Eloc b ofs bf ty)
                    (.Ebinop op (.Eval v₁ ty)
                      (.Eval (.Vint I32.one) type_int32s)
                      (incrdecr_type ty)) ty)
                  (.Eval v₁ ty) ty
                topred (.Rred "red_postincr" r' m t)
        | none => incontext (fun x => .Epostincr id x ty)
            (step_expr .LV l m)
    | .RV, .Ecomma r₁ r₂ ty =>
        match is_val r₁ with
        | some _ => check_or_stuck (typeof r₂ = ty)
            (topred (.Rred "red_comma" r₂ m E0))
        | none => incontext (fun x => .Ecomma x r₂ ty)
            (step_expr .RV r₁ m)
    | .RV, .Eparen r₁ tycast ty =>
        match is_val r₁ with
        | some (v₁, ty₁) =>
            option_or_stuck (sem_cast v₁ ty₁ tycast m) fun v =>
              topred (.Rred "red_paren" (.Eval v ty) m E0)
        | none => incontext (fun x => .Eparen x tycast ty)
            (step_expr .RV r₁ m)
    | .RV, .Ecall r₁ rargs ty =>
        match is_val r₁, is_val_list rargs with
        | some (vf, tyf), some vtl =>
            match classify_fun tyf with
            | .fun_case_f tyargs tyres cconv =>
                option_or_stuck (Genv.find_funct ge.genv_genv vf) fun fd =>
                  option_or_stuck (sem_cast_arguments vtl tyargs m) fun vargs =>
                    check_or_stuck
                      (type_of_fundef fd = .Tfunction tyargs tyres cconv)
                      (topred (.Callred "red_call" fd vargs ty m))
            | _ => stuck
        | _, _ =>
            incontext2 (fun x => .Ecall x rargs ty)
              (step_expr .RV r₁ m)
              (fun x => .Ecall r₁ x ty)
              (step_exprlist rargs m)
    | .RV, .Ebuiltin ef tyargs rargs ty =>
        match is_val_list rargs with
        | some vtl =>
            option_or_stuck (sem_cast_arguments vtl tyargs m) fun vargs =>
              match do_external ge do_external_function do_inline_assembly
                  ef w vargs m with
              | none => stuck
              | some (_, t, v, m') =>
                  topred (.Rred "red_builtin" (.Eval v ty) m' t)
        | none => incontext (fun x => .Ebuiltin ef tyargs x ty)
            (step_exprlist rargs m)
    | _, _ => stuck

  def step_exprlist (rl : exprlist) (m : Mem) : reducts exprlist :=
    match rl with
    | .Enil => []
    | .Econs r₁ rs =>
        incontext2 (fun x => .Econs x rs) (step_expr .RV r₁ m)
          (fun x => .Econs r₁ x) (step_exprlist rs m)
end

/-! ### Technical properties of safe expressions -/

inductive imm_safe_t : kind → expr → Mem → Prop where
  | imm_safe_t_val (v ty m) : imm_safe_t .RV (.Eval v ty) m
  | imm_safe_t_loc (b ofs ty bf m) :
      imm_safe_t .LV (.Eloc b ofs bf ty) m
  | imm_safe_t_lred (to C l m l' m')
      (hred : lred ge e l m l' m') (hctx : context .LV to C) :
      imm_safe_t to (C l) m
  | imm_safe_t_rred (to C r m t r' m' w')
      (hred : rred ge r m t r' m') (htrace : PossibleTrace w t w')
      (hctx : context .RV to C) :
      imm_safe_t to (C r) m
  | imm_safe_t_callred (to C r m fd args ty)
      (hred : callred ge r m fd args ty) (hctx : context .RV to C) :
      imm_safe_t to (C r) m

theorem imm_safe_t_imm_safe {k : kind} {a : expr} {m : Mem}
    (h : imm_safe_t ge e w k a m) : imm_safe ge e k a m := by
  cases h with
  | imm_safe_t_val => exact .imm_safe_val _ _ _
  | imm_safe_t_loc => exact .imm_safe_loc _ _ _ _ _
  | imm_safe_t_lred _ _ _ _ _ _ hred hctx =>
      exact .imm_safe_lred _ _ _ _ _ _ hred hctx
  | imm_safe_t_rred _ _ _ _ _ _ _ _ hred _ hctx =>
      exact .imm_safe_rred _ _ _ _ _ _ _ hred hctx
  | imm_safe_t_callred _ _ _ _ _ _ _ hred hctx =>
      exact .imm_safe_callred _ _ _ _ _ _ _ hred hctx

def exprlist_all_values : exprlist → Prop
  | .Enil => True
  | .Econs (.Eval _ _) rl => exprlist_all_values rl
  | .Econs _ _ => False

def invert_expr_prop (a : expr) (m : Mem) : Prop :=
  match a with
  | .Eloc .. => False
  | .Evar x ty =>
      ∃ b, PTree.get x e = some (b, ty) ∨
        (PTree.get x e = none ∧ Genv.find_symbol ge.genv_genv x = some b)
  | .Ederef (.Eval v _) _ => ∃ b ofs, v = .Vptr b ofs
  | .Eaddrof (.Eloc _ _ bf _) _ => bf = .Full
  | .Efield (.Eval v ty₁) f _ =>
      ∃ b ofs, v = .Vptr b ofs ∧
        match ty₁ with
        | .Tstruct id _ =>
            ∃ co delta bf, PTree.get id ge.genv_cenv = some co ∧
              field_offset ge.genv_cenv f co.co_members = .ok (delta, bf)
        | .Tunion id _ =>
            ∃ co delta bf, PTree.get id ge.genv_cenv = some co ∧
              union_field_offset ge.genv_cenv f co.co_members = .ok (delta, bf)
        | _ => False
  | .Eval .. => False
  | .Evalof (.Eloc b ofs bf ty') ty =>
      ty' = ty ∧ ∃ t v w', deref_loc ge ty m b ofs bf t v ∧
        PossibleTrace w t w'
  | .Eunop op (.Eval v₁ ty₁) _ =>
      ∃ v, sem_unary_operation op v₁ ty₁ m = some v
  | .Ebinop op (.Eval v₁ ty₁) (.Eval v₂ ty₂) _ =>
      ∃ v, sem_binary_operation ge.genv_cenv op v₁ ty₁ v₂ ty₂ m = some v
  | .Ecast (.Eval v₁ ty₁) ty => ∃ v, sem_cast v₁ ty₁ ty m = some v
  | .Eseqand (.Eval v₁ ty₁) _ _ => ∃ b, bool_val v₁ ty₁ m = some b
  | .Eseqor (.Eval v₁ ty₁) _ _ => ∃ b, bool_val v₁ ty₁ m = some b
  | .Econdition (.Eval v₁ ty₁) _ _ _ =>
      ∃ b, bool_val v₁ ty₁ m = some b
  | .Eassign (.Eloc b ofs bf ty₁) (.Eval v₂ ty₂) ty =>
      ∃ v m' v' t w', ty = ty₁ ∧ sem_cast v₂ ty₂ ty₁ m = some v ∧
        assign_loc ge ty₁ m b ofs bf v t m' v' ∧ PossibleTrace w t w'
  | .Eassignop _ (.Eloc b ofs bf ty₁) (.Eval _ _) _ ty =>
      ∃ t v₁ w', ty = ty₁ ∧ deref_loc ge ty₁ m b ofs bf t v₁ ∧
        PossibleTrace w t w'
  | .Epostincr _ (.Eloc b ofs bf ty₁) ty =>
      ∃ t v₁ w', ty = ty₁ ∧ deref_loc ge ty m b ofs bf t v₁ ∧
        PossibleTrace w t w'
  | .Ecomma (.Eval _ _) r₂ ty => typeof r₂ = ty
  | .Eparen (.Eval v₁ ty₁) tycast _ =>
      ∃ v, sem_cast v₁ ty₁ tycast m = some v
  | .Ecall (.Eval vf tyf) rargs _ =>
      exprlist_all_values rargs →
        ∃ tyargs tyres cconv fd vl,
          classify_fun tyf = .fun_case_f tyargs tyres cconv ∧
          Genv.find_funct ge.genv_genv vf = some fd ∧
          cast_arguments m rargs tyargs vl ∧
          type_of_fundef fd = .Tfunction tyargs tyres cconv
  | .Ebuiltin ef tyargs rargs _ =>
      exprlist_all_values rargs →
        ∃ vargs t vres m' w', cast_arguments m rargs tyargs vargs ∧
          external_call ef ge vargs m t vres m' ∧ PossibleTrace w t w'
  | _ => True

theorem lred_invert {l l' : expr} {m m' : Mem}
    (hred : lred ge e l m l' m') : invert_expr_prop ge e w l m := by
  cases hred
  case red_var_local =>
    simp only [invert_expr_prop]
    exact ⟨_, Or.inl (by assumption)⟩
  case red_var_global =>
    simp only [invert_expr_prop]
    exact ⟨_, Or.inr ⟨by assumption, by assumption⟩⟩
  case red_deref =>
    simp [invert_expr_prop]
  case red_field_struct =>
    rename_i b ofs id co a f ty delta bf hcomp hoffset
    simp only [invert_expr_prop]
    exact ⟨b, ofs, rfl, co, delta, bf, hcomp, hoffset⟩
  case red_field_union =>
    rename_i b ofs id co a f ty delta bf hcomp hoffset
    simp only [invert_expr_prop]
    exact ⟨b, ofs, rfl, co, delta, bf, hcomp, hoffset⟩

theorem rred_invert {w' : World} {r r' : expr} {m m' : Mem} {t : Trace}
    (hred : rred ge r m t r' m') (htrace : PossibleTrace w t w') :
    invert_expr_prop ge e w r m := by
  cases hred
  case red_rvalof =>
    rename_i b ofs bf ty v hderef
    simp only [invert_expr_prop]
    exact ⟨trivial, t, v, w', hderef, htrace⟩
  case red_addrof => simp [invert_expr_prop]
  case red_unop =>
    simp only [invert_expr_prop]
    exact ⟨_, by assumption⟩
  case red_binop =>
    simp only [invert_expr_prop]
    exact ⟨_, by assumption⟩
  case red_cast =>
    simp only [invert_expr_prop]
    exact ⟨_, by assumption⟩
  case red_seqand_true =>
    simp only [invert_expr_prop]
    exact ⟨true, by assumption⟩
  case red_seqand_false =>
    simp only [invert_expr_prop]
    exact ⟨false, by assumption⟩
  case red_seqor_true =>
    simp only [invert_expr_prop]
    exact ⟨true, by assumption⟩
  case red_seqor_false =>
    simp only [invert_expr_prop]
    exact ⟨false, by assumption⟩
  case red_condition =>
    simp only [invert_expr_prop]
    exact ⟨_, by assumption⟩
  case red_sizeof => trivial
  case red_alignof => trivial
  case red_assign =>
    simp only [invert_expr_prop]
    exact ⟨_, _, _, t, w', trivial, by assumption, by assumption, htrace⟩
  case red_assignop =>
    simp only [invert_expr_prop]
    exact ⟨t, _, w', trivial, by assumption, htrace⟩
  case red_postincr =>
    simp only [invert_expr_prop]
    exact ⟨t, _, w', trivial, by assumption, htrace⟩
  case red_comma =>
    simp only [invert_expr_prop]
    assumption
  case red_paren =>
    simp only [invert_expr_prop]
    exact ⟨_, by assumption⟩
  case red_builtin =>
    simp only [invert_expr_prop]
    intro _
    exact ⟨_, _, _, _, w', by assumption, by assumption, htrace⟩

theorem callred_invert {r : expr} {fd : fundef} {args : List Val}
    {ty : Ctypes.type} {m : Mem} (hred : callred ge r m fd args ty) :
    invert_expr_prop ge e w r m := by
  cases hred
  case red_call =>
    rename_i vf tyf tyargs tyres cconv el hclass hfind htype hargs
    simp only [invert_expr_prop]
    intro _
    exact ⟨tyargs, tyres, cconv, fd, args, hclass, hfind, hargs, htype⟩

private theorem invert_expr_context_left
    (fromKind toKind : kind) (C : expr → expr)
    (hctx : context fromKind toKind C) (a : expr) (m : Mem)
    (ha : invert_expr_prop ge e w a m) :
    invert_expr_prop ge e w (C a) m := by
  exact @context.rec fromKind
    (fun _ C _ => ∀ a m, invert_expr_prop ge e w a m →
      invert_expr_prop ge e w (C a) m)
    (fun C _ => ∀ a m, invert_expr_prop ge e w a m →
      ¬ exprlist_all_values (C a))
    (fun a _ ha => ha)
    (fun C _ _ ih a m ha => by
      dsimp only
      have hi := ih a m ha
      cases hca : C a <;> rw [hca] at hi
      all_goals first | exact hi.elim | trivial)
    (fun C _ _ _ ih a m ha => by
      dsimp only
      have hi := ih a m ha
      cases hca : C a <;> rw [hca] at hi
      all_goals first | exact hi.elim | trivial)
    (fun C _ _ ih a m ha => by
      dsimp only
      have hi := ih a m ha
      cases hca : C a <;> rw [hca] at hi
      all_goals first | exact hi.elim | trivial)
    (fun C _ _ ih a m ha => by
      dsimp only
      have hi := ih a m ha
      cases hca : C a <;> rw [hca] at hi
      all_goals first | exact hi.elim | trivial)
    (fun C _ _ _ ih a m ha => by
      dsimp only
      have hi := ih a m ha
      cases hca : C a <;> rw [hca] at hi
      all_goals first | exact hi.elim | trivial)
    (fun C _ _ _ _ ih a m ha => by
      dsimp only
      have hi := ih a m ha
      cases hca : C a <;> rw [hca] at hi
      all_goals first | exact hi.elim | trivial)
    (fun C _ e₁ _ _ ih a m ha => by
      dsimp only
      cases e₁ <;> try trivial
      have hi := ih a m ha
      cases hca : C a <;> rw [hca] at hi
      all_goals first | exact hi.elim | trivial)
    (fun C _ _ ih a m ha => by
      dsimp only
      have hi := ih a m ha
      cases hca : C a <;> rw [hca] at hi
      all_goals first | exact hi.elim | trivial)
    (fun C _ _ _ ih a m ha => by
      dsimp only
      have hi := ih a m ha
      cases hca : C a <;> rw [hca] at hi
      all_goals first | exact hi.elim | trivial)
    (fun C _ _ _ ih a m ha => by
      dsimp only
      have hi := ih a m ha
      cases hca : C a <;> rw [hca] at hi
      all_goals first | exact hi.elim | trivial)
    (fun C _ _ _ _ ih a m ha => by
      dsimp only
      have hi := ih a m ha
      cases hca : C a <;> rw [hca] at hi
      all_goals first | exact hi.elim | trivial)
    (fun C _ _ _ ih a m ha => by
      dsimp only
      have hi := ih a m ha
      cases hca : C a <;> rw [hca] at hi
      all_goals first | exact hi.elim | trivial)
    (fun C e₁ _ _ ih a m ha => by
      dsimp only
      cases e₁ <;> try trivial
      have hi := ih a m ha
      cases hca : C a <;> rw [hca] at hi
      all_goals first | exact hi.elim | trivial)
    (fun C _ _ _ _ _ ih a m ha => by
      dsimp only
      have hi := ih a m ha
      cases hca : C a <;> rw [hca] at hi
      all_goals first | exact hi.elim | trivial)
    (fun C _ e₁ _ _ _ ih a m ha => by
      dsimp only
      cases e₁ <;> try trivial
      have hi := ih a m ha
      cases hca : C a <;> rw [hca] at hi
      all_goals first | exact hi.elim | trivial)
    (fun C _ _ _ ih a m ha => by
      dsimp only
      have hi := ih a m ha
      cases hca : C a <;> rw [hca] at hi
      all_goals first | exact hi.elim | trivial)
    (fun C _ _ _ ih a m ha => by
      dsimp only
      have hi := ih a m ha
      cases hca : C a <;> rw [hca] at hi
      all_goals first | exact hi.elim | trivial)
    (fun C e₁ _ _ ih a m ha => by
      dsimp only
      cases e₁ with
      | Eval =>
          intro hall
          exact False.elim (ih a m ha hall)
      | _ => trivial)
    (fun C _ _ _ _ ih a m ha => by
      dsimp only
      intro hall
      exact False.elim (ih a m ha hall))
    (fun C _ _ _ ih a m ha => by
      dsimp only
      have hi := ih a m ha
      cases hca : C a <;> rw [hca] at hi
      all_goals first | exact hi.elim | trivial)
    (fun C _ _ _ ih a m ha => by
      dsimp only
      have hi := ih a m ha
      cases hca : C a <;> rw [hca] at hi
      all_goals first | exact hi.elim | trivial)
    (fun C _ _ ih a m ha => by
      dsimp only
      have hi := ih a m ha
      intro hall
      cases hca : C a <;> rw [hca] at hi hall
      all_goals first | exact hi.elim | exact hall.elim)
    (fun C e₁ _ ih a m ha => by
      dsimp only
      intro hall
      cases e₁ with
      | Eval => exact ih a m ha hall
      | _ => exact False.elim hall)
    toKind C hctx a m ha

private theorem invert_expr_context_list (fromKind : kind)
    (C : expr → exprlist) (hctx : contextlist fromKind C)
    (a : expr) (m : Mem) (ha : invert_expr_prop ge e w a m) :
    ¬ exprlist_all_values (C a) := by
  let callC : expr → expr := fun x =>
    .Ecall (.Eval .Vundef .Tvoid) (C x) .Tvoid
  have hc : context fromKind .RV callC :=
    .ctx_call_right fromKind C (.Eval .Vundef .Tvoid) .Tvoid hctx
  have hp := invert_expr_context_left ge e w fromKind .RV callC hc a m ha
  dsimp only [callC, invert_expr_prop] at hp
  intro hall
  obtain ⟨tyargs, tyres, cconv, fd, vl, hclass, _⟩ := hp hall
  simp only [classify_fun] at hclass
  cases hclass

theorem invert_expr_context :
    (∀ fromKind toKind C, context fromKind toKind C →
      ∀ a m, invert_expr_prop ge e w a m →
        invert_expr_prop ge e w (C a) m) ∧
    (∀ fromKind C, contextlist fromKind C →
      ∀ a m, invert_expr_prop ge e w a m →
        ¬ exprlist_all_values (C a)) := by
  constructor
  · exact fun fromKind toKind C hctx a m ha =>
      invert_expr_context_left ge e w fromKind toKind C hctx a m ha
  · exact fun fromKind C hctx a m ha =>
      invert_expr_context_list ge e w fromKind C hctx a m ha

private def invert_expr_result (a : expr) (m : Mem) : Prop :=
  match a with
  | .Eloc .. => True
  | .Eval .. => True
  | _ => invert_expr_prop ge e w a m

private theorem finish_invert_expr (a : expr) (m : Mem)
    (ha : invert_expr_prop ge e w a m) : invert_expr_result ge e w a m := by
  cases a <;> first | trivial | exact ha

theorem imm_safe_t_inv {k : kind} {a : expr} {m : Mem}
    : imm_safe_t ge e w k a m →
    match a with
    | .Eloc .. => True
    | .Eval .. => True
    | _ => invert_expr_prop ge e w a m := by
  intro h
  change invert_expr_result ge e w a m
  cases h with
  | imm_safe_t_val => trivial
  | imm_safe_t_loc => trivial
  | imm_safe_t_lred to C l m l' m' hred hctx =>
      have hi := invert_expr_context_left ge e w .LV k C hctx l m
        (lred_invert ge e w hred)
      cases hca : C l <;> rw [hca] at hi
      all_goals first | trivial | exact hi
  | imm_safe_t_rred to C r m t r' m' w' hred htrace hctx =>
      have hi := invert_expr_context_left ge e w .RV k C hctx r m
        (rred_invert ge e w hred htrace)
      cases hca : C r <;> rw [hca] at hi
      all_goals first | trivial | exact hi
  | imm_safe_t_callred to C r m fd args ty hred hctx =>
      have hi := invert_expr_context_left ge e w .RV k C hctx r m
        (callred_invert ge e w hred)
      cases hca : C r <;> rw [hca] at hi
      all_goals first | trivial | exact hi

omit [ExternalCalls] in
theorem context_compose {k₂ k₃ : kind} {C₂ : expr → expr}
    (h₂ : context k₂ k₃ C₂) {k₁ : kind} {C₁ : expr → expr}
    (h₁ : context k₁ k₂ C₁) :
    context k₁ k₃ (fun x => C₂ (C₁ x)) :=
  Cstrategy.context_compose k₂ k₃ C₂ h₂ k₁ C₁ h₁

omit [ExternalCalls] in
theorem contextlist_compose {k₂ : kind} {C₂ : expr → exprlist}
    (h₂ : contextlist k₂ C₂) {k₁ : kind} {C₁ : expr → expr}
    (h₁ : context k₁ k₂ C₁) :
    contextlist k₁ (fun x => C₂ (C₁ x)) :=
  Cstrategy.contextlist_compose k₂ C₂ h₂ k₁ C₁ h₁

/-! ### Soundness of executable expression reduction -/

def reduction_ok (k : kind) (a : expr) (m : Mem) (rd : reduction) : Prop :=
  match k, rd with
  | .LV, .Lred _ l' m' => lred ge e a m l' m'
  | .RV, .Rred _ r' m' t =>
      rred ge a m t r' m' ∧ ∃ w', PossibleTrace w t w'
  | .RV, .Callred _ fd args tyres m' =>
      callred ge a m fd args tyres ∧ m' = m
  | .LV, .Stuckred => ¬ imm_safe_t ge e w k a m
  | .RV, .Stuckred => ¬ imm_safe_t ge e w k a m
  | _, _ => False

def reducts_ok (k : kind) (a : expr) (m : Mem)
    (ll : reducts expr) : Prop :=
  (∀ C rd, (C, rd) ∈ ll →
    ∃ a' k', context k' k C ∧ a = C a' ∧
      reduction_ok ge e w k' a' m rd) ∧
  (ll = [] → match k with
    | .LV => is_loc a ≠ none
    | .RV => is_val a ≠ none)

def list_reducts_ok (al : exprlist) (m : Mem)
    (ll : reducts exprlist) : Prop :=
  (∀ C rd, (C, rd) ∈ ll →
    ∃ a' k', contextlist k' C ∧ al = C a' ∧
      reduction_ok ge e w k' a' m rd) ∧
  (ll = [] → is_val_list al ≠ none)

omit [ExternalCalls] in
theorem sem_cast_arguments_sound {m : Mem} {rargs : exprlist}
    {vtl : List (Val × Ctypes.type)} {tyargs : List Ctypes.type}
    {vargs : List Val}
    (hvals : is_val_list rargs = some vtl)
    (hcast : sem_cast_arguments vtl tyargs m = some vargs) :
    cast_arguments m rargs tyargs vargs := by
  induction vtl generalizing rargs tyargs vargs with
  | nil =>
      cases rargs with
      | Enil =>
          cases tyargs <;> simp [sem_cast_arguments] at hcast
          subst vargs
          exact .cast_args_nil
      | Econs a al =>
          cases hv : is_val a with
          | none => simp [is_val_list, hv] at hvals
          | some vt =>
              cases ht : is_val_list al <;>
                simp [is_val_list, hv, ht] at hvals
  | cons vt vtl ih =>
      cases rargs with
      | Enil => simp [is_val_list] at hvals
      | Econs a al =>
          cases hv : is_val a with
          | none => simp [is_val_list, hv] at hvals
          | some vt' =>
              cases htail : is_val_list al with
              | none => simp [is_val_list, hv, htail] at hvals
              | some vtl' =>
                  simp [is_val_list, hv, htail] at hvals
                  rcases hvals with ⟨hhead, hrest⟩
                  rw [hhead] at hv
                  rw [hrest] at htail
                  rcases vt with ⟨v, ty⟩
                  cases tyargs with
                  | nil => simp [sem_cast_arguments] at hcast
                  | cons targ tyargs =>
                      cases hc : sem_cast v ty targ m with
                      | none => simp [sem_cast_arguments, hc] at hcast
                      | some v' =>
                          cases hcs : sem_cast_arguments vtl tyargs m with
                          | none => simp [sem_cast_arguments, hc, hcs] at hcast
                          | some vl =>
                              simp [sem_cast_arguments, hc, hcs] at hcast
                              subst vargs
                              rw [is_val_inv hv]
                              exact .cast_args_cons v ty al targ tyargs v' vl hc
                                (ih htail hcs)

omit [ExternalCalls] in
theorem sem_cast_arguments_complete {m : Mem} {al : exprlist}
    {tyl : List Ctypes.type} {vl : List Val}
    (h : cast_arguments m al tyl vl) :
    ∃ vtl, is_val_list al = some vtl ∧
      sem_cast_arguments vtl tyl m = some vl := by
  induction h with
  | cast_args_nil =>
      exact ⟨[], rfl, rfl⟩
  | cast_args_cons v ty el targ₁ targs v₁ vl hcast _ ih =>
      obtain ⟨vtl, hvals, htail⟩ := ih
      refine ⟨(v, ty) :: vtl, ?_, ?_⟩
      · simp [is_val_list, is_val, hvals]
      · simp [sem_cast_arguments, hcast, htail]

theorem topred_ok {k : kind} {a : expr} {m : Mem} {rd : reduction}
    (h : reduction_ok ge e w k a m rd) :
    reducts_ok ge e w k a m (topred rd) := by
  constructor
  · intro C rd' hin
    simp [topred] at hin
    rcases hin with ⟨rfl, rfl⟩
    exact ⟨a, k, .ctx_top k, rfl, h⟩
  · intro hnil
    simp [topred] at hnil

theorem stuck_ok {k : kind} {a : expr} {m : Mem}
    (h : ¬ imm_safe_t ge e w k a m) :
    reducts_ok ge e w k a m stuck := by
  constructor
  · intro C rd hin
    simp [stuck] at hin
    rcases hin with ⟨rfl, rfl⟩
    refine ⟨a, k, .ctx_top k, rfl, ?_⟩
    cases k <;> exact h
  · intro hnil
    simp [stuck] at hnil

theorem wrong_kind_ok {k : kind} {a : expr} {m : Mem}
    (h : k ≠ expr_kind a) :
    reducts_ok ge e w k a m stuck := by
  apply stuck_ok
  intro hs
  apply h
  exact (Cstrategy.imm_safe_kind ge e k a m
    (imm_safe_t_imm_safe ge e w hs)).symm

theorem not_invert_ok {k : kind} {a : expr} {m : Mem}
    (h : match a with
      | .Eloc .. => False
      | .Eval .. => False
      | _ => invert_expr_prop ge e w a m → False) :
    reducts_ok ge e w k a m stuck := by
  apply stuck_ok
  intro hs
  have hi := imm_safe_t_inv ge e w hs
  cases a <;> simp_all

theorem incontext_ok {k : kind} {a : expr} {m : Mem}
    {C : expr → expr} {res : reducts expr} {k' : kind} {a' : expr}
    (hok : reducts_ok ge e w k' a' m res)
    (ha : a = C a') (hctx : context k' k C)
    (hnormal : match k' with
      | .LV => is_loc a' = none
      | .RV => is_val a' = none) :
    reducts_ok ge e w k a m (incontext C res) := by
  rcases hok with ⟨hmem, hempty⟩
  constructor
  · intro C' rd hin
    rcases List.mem_map.mp hin with ⟨⟨C₁, rd₁⟩, hin₁, hpair⟩
    simp only at hpair
    cases hpair
    obtain ⟨a'', k'', hctx₁, heq, hred⟩ := hmem C₁ rd hin₁
    refine ⟨a'', k'', context_compose hctx hctx₁, ?_, hred⟩
    rw [ha, heq]
  · intro hnil
    have hres : res = [] := by
      simpa [incontext] using hnil
    have hnonempty := hempty hres
    cases k' <;> simp_all

theorem incontext2_ok {k : kind} {a : expr} {m : Mem}
    {k₁ : kind} {a₁ : expr} {res₁ : reducts expr}
    {k₂ : kind} {a₂ : expr} {res₂ : reducts expr}
    {C₁ C₂ : expr → expr}
    (hok₁ : reducts_ok ge e w k₁ a₁ m res₁)
    (hok₂ : reducts_ok ge e w k₂ a₂ m res₂)
    (ha₁ : a = C₁ a₁) (ha₂ : a = C₂ a₂)
    (hctx₁ : context k₁ k C₁) (hctx₂ : context k₂ k C₂)
    (hnormal :
      (match k₁ with
        | .LV => is_loc a₁ = none
        | .RV => is_val a₁ = none) ∨
      (match k₂ with
        | .LV => is_loc a₂ = none
        | .RV => is_val a₂ = none)) :
    reducts_ok ge e w k a m (incontext2 C₁ res₁ C₂ res₂) := by
  rcases hok₁ with ⟨hmem₁, hempty₁⟩
  rcases hok₂ with ⟨hmem₂, hempty₂⟩
  constructor
  · intro C' rd hin
    simp only [incontext2, List.mem_append] at hin
    cases hin with
    | inl hin =>
        rcases List.mem_map.mp hin with ⟨⟨C', rd'⟩, hin', hpair⟩
        simp only at hpair
        cases hpair
        obtain ⟨a'', k'', hctx, heq, hred⟩ := hmem₁ C' rd hin'
        refine ⟨a'', k'', context_compose hctx₁ hctx, ?_, hred⟩
        rw [ha₁, heq]
      | inr hin =>
        rcases List.mem_map.mp hin with ⟨⟨C', rd'⟩, hin', hpair⟩
        simp only at hpair
        cases hpair
        obtain ⟨a'', k'', hctx, heq, hred⟩ := hmem₂ C' rd hin'
        refine ⟨a'', k'', context_compose hctx₂ hctx, ?_, hred⟩
        rw [ha₂, heq]
  · intro hnil
    have hs : incontext C₁ res₁ = [] ∧
        incontext C₂ res₂ = [] := by
      simpa [incontext2] using hnil
    have hr₁ : res₁ = [] := by simpa [incontext] using hs.1
    have hr₂ : res₂ = [] := by simpa [incontext] using hs.2
    have hn₁ := hempty₁ hr₁
    have hn₂ := hempty₂ hr₂
    cases hnormal with
    | inl h => cases k₁ <;> simp_all
    | inr h => cases k₂ <;> simp_all

theorem incontext_list_ok {ef : ExternalFunction}
    {tyargs : List Ctypes.type} {al : exprlist} {ty : Ctypes.type}
    {m : Mem} {res : reducts exprlist}
    (hok : list_reducts_ok ge e w al m res)
    (hnormal : is_val_list al = none) :
    reducts_ok ge e w .RV (.Ebuiltin ef tyargs al ty) m
      (incontext (fun x => .Ebuiltin ef tyargs x ty) res) := by
  rcases hok with ⟨hmem, hempty⟩
  constructor
  · intro C' rd hin
    rcases List.mem_map.mp hin with ⟨⟨C₁, rd₁⟩, hin₁, hpair⟩
    simp only at hpair
    cases hpair
    obtain ⟨a'', k'', hctx, heq, hred⟩ := hmem C₁ rd hin₁
    refine ⟨a'', k'', .ctx_builtin k'' C₁ ef tyargs ty hctx, ?_, hred⟩
    rw [heq]
  · intro hnil
    have hres : res = [] := by simpa [incontext] using hnil
    exact False.elim (hempty hres hnormal)

theorem incontext2_list_ok {a₁ : expr} {a₂ : exprlist}
    {ty : Ctypes.type} {m : Mem}
    {res₁ : reducts expr} {res₂ : reducts exprlist}
    (hok₁ : reducts_ok ge e w .RV a₁ m res₁)
    (hok₂ : list_reducts_ok ge e w a₂ m res₂)
    (hnormal : is_val a₁ = none ∨ is_val_list a₂ = none) :
    reducts_ok ge e w .RV (.Ecall a₁ a₂ ty) m
      (incontext2 (fun x => .Ecall x a₂ ty) res₁
        (fun x => .Ecall a₁ x ty) res₂) := by
  rcases hok₁ with ⟨hmem₁, hempty₁⟩
  rcases hok₂ with ⟨hmem₂, hempty₂⟩
  constructor
  · intro C' rd hin
    simp only [incontext2, List.mem_append] at hin
    cases hin with
    | inl hin =>
        rcases List.mem_map.mp hin with ⟨⟨C', rd'⟩, hin', hpair⟩
        simp only at hpair
        cases hpair
        obtain ⟨a'', k'', hctx, heq, hred⟩ := hmem₁ C' rd hin'
        refine ⟨a'', k'', .ctx_call_left k'' C' a₂ ty hctx, ?_, hred⟩
        rw [heq]
    | inr hin =>
        rcases List.mem_map.mp hin with ⟨⟨C', rd'⟩, hin', hpair⟩
        simp only at hpair
        cases hpair
        obtain ⟨a'', k'', hctx, heq, hred⟩ := hmem₂ C' rd hin'
        refine ⟨a'', k'', .ctx_call_right k'' C' a₁ ty hctx, ?_, hred⟩
        rw [heq]
  · intro hnil
    have hs : incontext (fun x => expr.Ecall x a₂ ty) res₁ = [] ∧
        incontext (fun x => expr.Ecall a₁ x ty) res₂ = [] := by
      simpa [incontext2] using hnil
    have hr₁ : res₁ = [] := by simpa [incontext] using hs.1
    have hr₂ : res₂ = [] := by simpa [incontext] using hs.2
    cases hnormal with
    | inl h => exact False.elim (hempty₁ hr₁ h)
    | inr h => exact False.elim (hempty₂ hr₂ h)

theorem incontext2_list_ok' {a₁ : expr} {a₂ : exprlist} {m : Mem}
    {res₁ : reducts expr} {res₂ : reducts exprlist}
    (hok₁ : reducts_ok ge e w .RV a₁ m res₁)
    (hok₂ : list_reducts_ok ge e w a₂ m res₂) :
    list_reducts_ok ge e w (.Econs a₁ a₂) m
      (incontext2 (fun x => .Econs x a₂) res₁
        (fun x => .Econs a₁ x) res₂) := by
  rcases hok₁ with ⟨hmem₁, hempty₁⟩
  rcases hok₂ with ⟨hmem₂, hempty₂⟩
  constructor
  · intro C' rd hin
    simp only [incontext2, List.mem_append] at hin
    cases hin with
    | inl hin =>
        rcases List.mem_map.mp hin with ⟨⟨C', rd'⟩, hin', hpair⟩
        simp only at hpair
        cases hpair
        obtain ⟨a'', k'', hctx, heq, hred⟩ := hmem₁ C' rd hin'
        refine ⟨a'', k'', .ctx_list_head k'' C' a₂ hctx, ?_, hred⟩
        rw [heq]
    | inr hin =>
        rcases List.mem_map.mp hin with ⟨⟨C', rd'⟩, hin', hpair⟩
        simp only at hpair
        cases hpair
        obtain ⟨a'', k'', hctx, heq, hred⟩ := hmem₂ C' rd hin'
        refine ⟨a'', k'', .ctx_list_tail k'' C' a₁ hctx, ?_, hred⟩
        rw [heq]
  · intro hnil
    have hs : incontext (fun x => exprlist.Econs x a₂) res₁ = [] ∧
        incontext (fun x => exprlist.Econs a₁ x) res₂ = [] := by
      simpa [incontext2] using hnil
    have hr₁ : res₁ = [] := by simpa [incontext] using hs.1
    have hr₂ : res₂ = [] := by simpa [incontext] using hs.2
    have hn₁ := hempty₁ hr₁
    have hn₂ := hempty₂ hr₂
    intro hnone
    cases hv : is_val a₁ with
    | none => exact hn₁ hv
    | some vt =>
        cases hvl : is_val_list a₂ with
        | none => exact hn₂ hvl
        | some vtl => simp [is_val_list, hv, hvl] at hnone

omit [ExternalCalls] in
theorem is_val_list_all_values {al : exprlist}
    {vtl : List (Val × Ctypes.type)}
    (h : is_val_list al = some vtl) : exprlist_all_values al := by
  induction vtl generalizing al with
  | nil =>
      cases al with
      | Enil => trivial
      | Econs a al =>
          cases hv : is_val a with
          | none => simp [is_val_list, hv] at h
          | some vt =>
              cases ht : is_val_list al <;>
                simp [is_val_list, hv, ht] at h
  | cons vt vtl ih =>
      cases al with
      | Enil => simp [is_val_list] at h
      | Econs a al =>
          cases hv : is_val a with
          | none => simp [is_val_list, hv] at h
          | some vt' =>
              cases htail : is_val_list al with
              | none => simp [is_val_list, hv, htail] at h
              | some vtl' =>
                  simp [is_val_list, hv, htail] at h
                  rcases h with ⟨hhead, hrest⟩
                  rw [hhead] at hv
                  rw [hrest] at htail
                  rcases vt with ⟨v, ty⟩
                  rw [is_val_inv hv]
                  change exprlist_all_values al
                  exact ih htail

private theorem step_eval_sound (v : Val) (ty : Ctypes.type) :
    ∀ k m, reducts_ok ge e w k (.Eval v ty) m
      (step_expr ge do_external_function do_inline_assembly e w k (.Eval v ty) m) := by
  intro k m
  cases k with
  | LV =>
      simpa [step_expr] using
        (wrong_kind_ok ge e w (k := kind.LV) (a := expr.Eval v ty) (m := m)
          (by simp [expr_kind]))
  | RV =>
      constructor
      · intro C rd hin
        simp [step_expr] at hin
      · intro _
        simp [is_val]

private theorem step_loc_sound (b : Block) (ofs : Ptrofs)
    (bf : bitfield) (ty : Ctypes.type) :
    ∀ k m, reducts_ok ge e w k (.Eloc b ofs bf ty) m
      (step_expr ge do_external_function do_inline_assembly e w k
        (.Eloc b ofs bf ty) m) := by
  intro k m
  cases k with
  | LV =>
      constructor
      · intro C rd hin
        simp [step_expr] at hin
      · intro _
        simp [is_loc]
  | RV =>
      simpa [step_expr] using
        (wrong_kind_ok ge e w (k := kind.RV)
          (a := expr.Eloc b ofs bf ty) (m := m) (by simp [expr_kind]))

private theorem step_sizeof_sound (ty' ty : Ctypes.type) :
    ∀ k m, reducts_ok ge e w k (.Esizeof ty' ty) m
      (step_expr ge do_external_function do_inline_assembly e w k
        (.Esizeof ty' ty) m) := by
  intro k m
  cases k with
  | LV =>
      simpa [step_expr] using
        (wrong_kind_ok ge e w (k := kind.LV)
          (a := expr.Esizeof ty' ty) (m := m) (by simp [expr_kind]))
  | RV =>
      apply topred_ok
      exact ⟨.red_sizeof ty' ty m, w, .possible_trace_nil w⟩

private theorem step_alignof_sound (ty' ty : Ctypes.type) :
    ∀ k m, reducts_ok ge e w k (.Ealignof ty' ty) m
      (step_expr ge do_external_function do_inline_assembly e w k
        (.Ealignof ty' ty) m) := by
  intro k m
  cases k with
  | LV =>
      simpa [step_expr] using
        (wrong_kind_ok ge e w (k := kind.LV)
          (a := expr.Ealignof ty' ty) (m := m) (by simp [expr_kind]))
  | RV =>
      apply topred_ok
      exact ⟨.red_alignof ty' ty m, w, .possible_trace_nil w⟩

private theorem step_enil_sound : ∀ m,
    list_reducts_ok ge e w .Enil m
      (step_exprlist ge do_external_function do_inline_assembly e w .Enil m) := by
  intro m
  constructor
  · intro C rd hin
    simp [step_exprlist] at hin
  · intro _
    simp [is_val_list]

private theorem step_econs_sound (r₁ : expr) (rl : exprlist)
    (hr₁ : ∀ k m, reducts_ok ge e w k r₁ m
      (step_expr ge do_external_function do_inline_assembly e w k r₁ m))
    (hrl : ∀ m, list_reducts_ok ge e w rl m
      (step_exprlist ge do_external_function do_inline_assembly e w rl m)) :
    ∀ m, list_reducts_ok ge e w (.Econs r₁ rl) m
      (step_exprlist ge do_external_function do_inline_assembly e w
        (.Econs r₁ rl) m) := by
  intro m
  simpa [step_exprlist] using
    (incontext2_list_ok' ge e w (hr₁ .RV m) (hrl m))

private theorem step_unop_sound (op : unary_operation) (r : expr)
    (ty : Ctypes.type)
    (hr : ∀ k m, reducts_ok ge e w k r m
      (step_expr ge do_external_function do_inline_assembly e w k r m)) :
    ∀ k m, reducts_ok ge e w k (.Eunop op r ty) m
      (step_expr ge do_external_function do_inline_assembly e w k
        (.Eunop op r ty) m) := by
  intro k m
  cases k with
  | LV =>
      simpa [step_expr] using
        (wrong_kind_ok ge e w (k := kind.LV)
          (a := expr.Eunop op r ty) (m := m) (by simp [expr_kind]))
  | RV =>
      cases hv : is_val r with
      | none =>
          simpa [step_expr, hv] using
            (incontext_ok ge e w (hr .RV m) rfl
              (.ctx_unop .RV id op ty (.ctx_top .RV)) hv)
      | some vt =>
          rcases vt with ⟨v, ty₁⟩
          have ha := is_val_inv hv
          subst r
          cases hs : sem_unary_operation op v ty₁ m with
          | none =>
              simpa [step_expr, is_val, option_or_stuck, hs] using
                (not_invert_ok ge e w
                  (k := kind.RV) (a := expr.Eunop op (.Eval v ty₁) ty)
                  (m := m) (by simp [invert_expr_prop, hs]))
          | some v' =>
              simpa [step_expr, is_val, option_or_stuck, hs] using
                (topred_ok ge e w
                  (k := kind.RV) (a := expr.Eunop op (.Eval v ty₁) ty)
                  (m := m) (rd := reduction.Rred "red_unop" (.Eval v' ty) m E0)
                  ⟨.red_unop op v ty₁ ty m v' hs,
                    w, .possible_trace_nil w⟩)

private theorem step_cast_sound (r : expr) (ty : Ctypes.type)
    (hr : ∀ k m, reducts_ok ge e w k r m
      (step_expr ge do_external_function do_inline_assembly e w k r m)) :
    ∀ k m, reducts_ok ge e w k (.Ecast r ty) m
      (step_expr ge do_external_function do_inline_assembly e w k
        (.Ecast r ty) m) := by
  intro k m
  cases k with
  | LV =>
      simpa [step_expr] using
        (wrong_kind_ok ge e w (k := kind.LV)
          (a := expr.Ecast r ty) (m := m) (by simp [expr_kind]))
  | RV =>
      cases hv : is_val r with
      | none =>
          simpa [step_expr, hv] using
            (incontext_ok ge e w (hr .RV m) rfl
              (.ctx_cast .RV id ty (.ctx_top .RV)) hv)
      | some vt =>
          rcases vt with ⟨v, ty₁⟩
          have ha := is_val_inv hv
          subst r
          cases hs : sem_cast v ty₁ ty m with
          | none =>
              simpa [step_expr, is_val, option_or_stuck, hs] using
                (not_invert_ok ge e w
                  (k := kind.RV) (a := expr.Ecast (.Eval v ty₁) ty)
                  (m := m) (by simp [invert_expr_prop, hs]))
          | some v' =>
              simpa [step_expr, is_val, option_or_stuck, hs] using
                (topred_ok ge e w
                  (k := kind.RV) (a := expr.Ecast (.Eval v ty₁) ty)
                  (m := m) (rd := reduction.Rred "red_cast" (.Eval v' ty) m E0)
                  ⟨.red_cast ty v ty₁ m v' hs,
                    w, .possible_trace_nil w⟩)

private theorem step_paren_sound (r : expr) (tycast ty : Ctypes.type)
    (hr : ∀ k m, reducts_ok ge e w k r m
      (step_expr ge do_external_function do_inline_assembly e w k r m)) :
    ∀ k m, reducts_ok ge e w k (.Eparen r tycast ty) m
      (step_expr ge do_external_function do_inline_assembly e w k
        (.Eparen r tycast ty) m) := by
  intro k m
  cases k with
  | LV =>
      simpa [step_expr] using
        (wrong_kind_ok ge e w (k := kind.LV)
          (a := expr.Eparen r tycast ty) (m := m) (by simp [expr_kind]))
  | RV =>
      cases hv : is_val r with
      | none =>
          simpa [step_expr, hv] using
            (incontext_ok ge e w (hr .RV m) rfl
              (.ctx_paren .RV id tycast ty (.ctx_top .RV)) hv)
      | some vt =>
          rcases vt with ⟨v, ty₁⟩
          have ha := is_val_inv hv
          subst r
          cases hs : sem_cast v ty₁ tycast m with
          | none =>
              simpa [step_expr, is_val, option_or_stuck, hs] using
                (not_invert_ok ge e w
                  (k := kind.RV)
                  (a := expr.Eparen (.Eval v ty₁) tycast ty)
                  (m := m) (by simp [invert_expr_prop, hs]))
          | some v' =>
              simpa [step_expr, is_val, option_or_stuck, hs] using
                (topred_ok ge e w
                  (k := kind.RV)
                  (a := expr.Eparen (.Eval v ty₁) tycast ty)
                  (m := m)
                  (rd := reduction.Rred "red_paren" (.Eval v' ty) m E0)
                  ⟨.red_paren v ty₁ tycast ty m v' hs,
                    w, .possible_trace_nil w⟩)

private theorem step_seqand_sound (r₁ r₂ : expr) (ty : Ctypes.type)
    (hr₁ : ∀ k m, reducts_ok ge e w k r₁ m
      (step_expr ge do_external_function do_inline_assembly e w k r₁ m)) :
    ∀ k m, reducts_ok ge e w k (.Eseqand r₁ r₂ ty) m
      (step_expr ge do_external_function do_inline_assembly e w k
        (.Eseqand r₁ r₂ ty) m) := by
  intro k m
  cases k with
  | LV =>
      simpa [step_expr] using
        (wrong_kind_ok ge e w (k := kind.LV)
          (a := expr.Eseqand r₁ r₂ ty) (m := m) (by simp [expr_kind]))
  | RV =>
      cases hv : is_val r₁ with
      | none =>
          simpa [step_expr, hv] using
            (incontext_ok ge e w (hr₁ .RV m) rfl
              (.ctx_seqand .RV id r₂ ty (.ctx_top .RV)) hv)
      | some vt =>
          rcases vt with ⟨v, ty₁⟩
          have ha := is_val_inv hv
          subst r₁
          cases hb : bool_val v ty₁ m with
          | none =>
              simpa [step_expr, is_val, option_or_stuck, hb] using
                (not_invert_ok ge e w
                  (k := kind.RV)
                  (a := expr.Eseqand (.Eval v ty₁) r₂ ty) (m := m)
                  (by simp [invert_expr_prop, hb]))
          | some b =>
              cases b with
              | false =>
                  simpa [step_expr, is_val, option_or_stuck, hb] using
                    (topred_ok ge e w
                      (k := kind.RV)
                      (a := expr.Eseqand (.Eval v ty₁) r₂ ty) (m := m)
                      (rd := reduction.Rred "red_seqand_false"
                        (.Eval (.Vint I32.zero) ty) m E0)
                      ⟨.red_seqand_false v ty₁ r₂ ty m hb,
                        w, .possible_trace_nil w⟩)
              | true =>
                  simpa [step_expr, is_val, option_or_stuck, hb] using
                    (topred_ok ge e w
                      (k := kind.RV)
                      (a := expr.Eseqand (.Eval v ty₁) r₂ ty) (m := m)
                      (rd := reduction.Rred "red_seqand_true"
                        (.Eparen r₂ type_bool ty) m E0)
                      ⟨.red_seqand_true v ty₁ r₂ ty m hb,
                        w, .possible_trace_nil w⟩)

private theorem step_seqor_sound (r₁ r₂ : expr) (ty : Ctypes.type)
    (hr₁ : ∀ k m, reducts_ok ge e w k r₁ m
      (step_expr ge do_external_function do_inline_assembly e w k r₁ m)) :
    ∀ k m, reducts_ok ge e w k (.Eseqor r₁ r₂ ty) m
      (step_expr ge do_external_function do_inline_assembly e w k
        (.Eseqor r₁ r₂ ty) m) := by
  intro k m
  cases k with
  | LV =>
      simpa [step_expr] using
        (wrong_kind_ok ge e w (k := kind.LV)
          (a := expr.Eseqor r₁ r₂ ty) (m := m) (by simp [expr_kind]))
  | RV =>
      cases hv : is_val r₁ with
      | none =>
          simpa [step_expr, hv] using
            (incontext_ok ge e w (hr₁ .RV m) rfl
              (.ctx_seqor .RV id r₂ ty (.ctx_top .RV)) hv)
      | some vt =>
          rcases vt with ⟨v, ty₁⟩
          have ha := is_val_inv hv
          subst r₁
          cases hb : bool_val v ty₁ m with
          | none =>
              simpa [step_expr, is_val, option_or_stuck, hb] using
                (not_invert_ok ge e w
                  (k := kind.RV)
                  (a := expr.Eseqor (.Eval v ty₁) r₂ ty) (m := m)
                  (by simp [invert_expr_prop, hb]))
          | some b =>
              cases b with
              | false =>
                  simpa [step_expr, is_val, option_or_stuck, hb] using
                    (topred_ok ge e w
                      (k := kind.RV)
                      (a := expr.Eseqor (.Eval v ty₁) r₂ ty) (m := m)
                      (rd := reduction.Rred "red_seqor_false"
                        (.Eparen r₂ type_bool ty) m E0)
                      ⟨.red_seqor_false v ty₁ r₂ ty m hb,
                        w, .possible_trace_nil w⟩)
              | true =>
                  simpa [step_expr, is_val, option_or_stuck, hb] using
                    (topred_ok ge e w
                      (k := kind.RV)
                      (a := expr.Eseqor (.Eval v ty₁) r₂ ty) (m := m)
                      (rd := reduction.Rred "red_seqor_true"
                        (.Eval (.Vint I32.one) ty) m E0)
                      ⟨.red_seqor_true v ty₁ r₂ ty m hb,
                        w, .possible_trace_nil w⟩)

private theorem step_condition_sound (r₁ r₂ r₃ : expr)
    (ty : Ctypes.type)
    (hr₁ : ∀ k m, reducts_ok ge e w k r₁ m
      (step_expr ge do_external_function do_inline_assembly e w k r₁ m)) :
    ∀ k m, reducts_ok ge e w k (.Econdition r₁ r₂ r₃ ty) m
      (step_expr ge do_external_function do_inline_assembly e w k
        (.Econdition r₁ r₂ r₃ ty) m) := by
  intro k m
  cases k with
  | LV =>
      simpa [step_expr] using
        (wrong_kind_ok ge e w (k := kind.LV)
          (a := expr.Econdition r₁ r₂ r₃ ty) (m := m)
          (by simp [expr_kind]))
  | RV =>
      cases hv : is_val r₁ with
      | none =>
          simpa [step_expr, hv] using
            (incontext_ok ge e w (hr₁ .RV m) rfl
              (.ctx_condition .RV id r₂ r₃ ty (.ctx_top .RV)) hv)
      | some vt =>
          rcases vt with ⟨v, ty₁⟩
          have ha := is_val_inv hv
          subst r₁
          cases hb : bool_val v ty₁ m with
          | none =>
              simpa [step_expr, is_val, option_or_stuck, hb] using
                (not_invert_ok ge e w
                  (k := kind.RV)
                  (a := expr.Econdition (.Eval v ty₁) r₂ r₃ ty)
                  (m := m) (by simp [invert_expr_prop, hb]))
          | some b =>
              simpa [step_expr, is_val, option_or_stuck, hb] using
                (topred_ok ge e w
                  (k := kind.RV)
                  (a := expr.Econdition (.Eval v ty₁) r₂ r₃ ty)
                  (m := m)
                  (rd := reduction.Rred "red_condition"
                    (.Eparen (if b then r₂ else r₃) ty ty) m E0)
                  ⟨.red_condition v ty₁ r₂ r₃ ty b m hb,
                    w, .possible_trace_nil w⟩)

private theorem step_comma_sound (r₁ r₂ : expr) (ty : Ctypes.type)
    (hr₁ : ∀ k m, reducts_ok ge e w k r₁ m
      (step_expr ge do_external_function do_inline_assembly e w k r₁ m)) :
    ∀ k m, reducts_ok ge e w k (.Ecomma r₁ r₂ ty) m
      (step_expr ge do_external_function do_inline_assembly e w k
        (.Ecomma r₁ r₂ ty) m) := by
  intro k m
  cases k with
  | LV =>
      simpa [step_expr] using
        (wrong_kind_ok ge e w (k := kind.LV)
          (a := expr.Ecomma r₁ r₂ ty) (m := m) (by simp [expr_kind]))
  | RV =>
      cases hv : is_val r₁ with
      | none =>
          simpa [step_expr, hv] using
            (incontext_ok ge e w (hr₁ .RV m) rfl
              (.ctx_comma .RV id r₂ ty (.ctx_top .RV)) hv)
      | some vt =>
          rcases vt with ⟨v, ty₁⟩
          have ha := is_val_inv hv
          subst r₁
          by_cases ht : typeof r₂ = ty
          · simpa [step_expr, is_val, check_or_stuck, ht] using
              (topred_ok ge e w
                (k := kind.RV) (a := expr.Ecomma (.Eval v ty₁) r₂ ty)
                (m := m) (rd := reduction.Rred "red_comma" r₂ m E0)
                ⟨.red_comma v ty₁ r₂ ty m ht,
                  w, .possible_trace_nil w⟩)
          · simpa [step_expr, is_val, check_or_stuck, ht] using
              (not_invert_ok ge e w
                (k := kind.RV) (a := expr.Ecomma (.Eval v ty₁) r₂ ty)
                (m := m) (by simp [invert_expr_prop, ht]))

private theorem step_binop_sound (op : binary_operation) (r₁ r₂ : expr)
    (ty : Ctypes.type)
    (hr₁ : ∀ k m, reducts_ok ge e w k r₁ m
      (step_expr ge do_external_function do_inline_assembly e w k r₁ m))
    (hr₂ : ∀ k m, reducts_ok ge e w k r₂ m
      (step_expr ge do_external_function do_inline_assembly e w k r₂ m)) :
    ∀ k m, reducts_ok ge e w k (.Ebinop op r₁ r₂ ty) m
      (step_expr ge do_external_function do_inline_assembly e w k
        (.Ebinop op r₁ r₂ ty) m) := by
  intro k m
  cases k with
  | LV =>
      simpa [step_expr] using
        (wrong_kind_ok ge e w (k := kind.LV)
          (a := expr.Ebinop op r₁ r₂ ty) (m := m) (by simp [expr_kind]))
  | RV =>
      cases hv₁ : is_val r₁ with
      | none =>
          simpa [step_expr, hv₁] using
            (incontext2_ok ge e w (hr₁ .RV m) (hr₂ .RV m) rfl rfl
              (.ctx_binop_left .RV id op r₂ ty (.ctx_top .RV))
              (.ctx_binop_right .RV id op r₁ ty (.ctx_top .RV))
              (Or.inl hv₁))
      | some vt₁ =>
          cases hv₂ : is_val r₂ with
          | none =>
              simpa [step_expr, hv₁, hv₂] using
                (incontext2_ok ge e w (hr₁ .RV m) (hr₂ .RV m) rfl rfl
                  (.ctx_binop_left .RV id op r₂ ty (.ctx_top .RV))
                  (.ctx_binop_right .RV id op r₁ ty (.ctx_top .RV))
                  (Or.inr hv₂))
          | some vt₂ =>
              rcases vt₁ with ⟨v₁, ty₁⟩
              rcases vt₂ with ⟨v₂, ty₂⟩
              have ha₁ := is_val_inv hv₁
              have ha₂ := is_val_inv hv₂
              subst r₁
              subst r₂
              cases hs : sem_binary_operation ge.genv_cenv op
                  v₁ ty₁ v₂ ty₂ m with
              | none =>
                  simpa [step_expr, is_val, option_or_stuck, hs] using
                    (not_invert_ok ge e w
                      (k := kind.RV)
                      (a := expr.Ebinop op (.Eval v₁ ty₁) (.Eval v₂ ty₂) ty)
                      (m := m) (by simp [invert_expr_prop, hs]))
              | some v =>
                  simpa [step_expr, is_val, option_or_stuck, hs] using
                    (topred_ok ge e w
                      (k := kind.RV)
                      (a := expr.Ebinop op (.Eval v₁ ty₁) (.Eval v₂ ty₂) ty)
                      (m := m)
                      (rd := reduction.Rred "red_binop" (.Eval v ty) m E0)
                      ⟨.red_binop op v₁ ty₁ v₂ ty₂ ty m v hs,
                        w, .possible_trace_nil w⟩)

private theorem step_var_sound (x : Ident) (ty : Ctypes.type) :
    ∀ k m, reducts_ok ge e w k (.Evar x ty) m
      (step_expr ge do_external_function do_inline_assembly e w k
        (.Evar x ty) m) := by
  intro k m
  cases k with
  | RV =>
      simpa [step_expr] using
        (wrong_kind_ok ge e w (k := kind.RV)
          (a := expr.Evar x ty) (m := m) (by simp [expr_kind]))
  | LV =>
      cases hlocal : PTree.get x e with
      | none =>
          cases hsymbol : Genv.find_symbol ge.genv_genv x with
          | none =>
              simpa [step_expr, hlocal, hsymbol, option_or_stuck] using
                (not_invert_ok ge e w
                  (k := kind.LV) (a := expr.Evar x ty) (m := m)
                  (by simp [invert_expr_prop, hlocal, hsymbol]))
          | some b =>
              simpa [step_expr, hlocal, hsymbol, option_or_stuck] using
                (topred_ok ge e w
                  (k := kind.LV) (a := expr.Evar x ty) (m := m)
                  (rd := reduction.Lred "red_var_global"
                    (.Eloc b POfs.zero .Full ty) m)
                  (.red_var_global x ty m b hlocal hsymbol))
      | some p =>
          rcases p with ⟨b, ty'⟩
          by_cases ht : ty = ty'
          · subst ty'
            simpa [step_expr, hlocal, check_or_stuck] using
              (topred_ok ge e w
                (k := kind.LV) (a := expr.Evar x ty) (m := m)
                (rd := reduction.Lred "red_var_local"
                  (.Eloc b POfs.zero .Full ty) m)
                (.red_var_local x ty m b hlocal))
          · simpa [step_expr, hlocal, check_or_stuck, ht] using
              (not_invert_ok ge e w
                (k := kind.LV) (a := expr.Evar x ty) (m := m)
                (by simp [invert_expr_prop, hlocal, Ne.symm ht]))

private theorem step_deref_sound (r : expr) (ty : Ctypes.type)
    (hr : ∀ k m, reducts_ok ge e w k r m
      (step_expr ge do_external_function do_inline_assembly e w k r m)) :
    ∀ k m, reducts_ok ge e w k (.Ederef r ty) m
      (step_expr ge do_external_function do_inline_assembly e w k
        (.Ederef r ty) m) := by
  intro k m
  cases k with
  | RV =>
      simpa [step_expr] using
        (wrong_kind_ok ge e w (k := kind.RV)
          (a := expr.Ederef r ty) (m := m) (by simp [expr_kind]))
  | LV =>
      cases hv : is_val r with
      | none =>
          simpa [step_expr, hv] using
            (incontext_ok ge e w (hr .RV m) rfl
              (.ctx_deref .RV id ty (.ctx_top .RV)) hv)
      | some vt =>
          rcases vt with ⟨v, ty₁⟩
          have ha := is_val_inv hv
          subst r
          cases v with
          | Vptr b ofs =>
              apply topred_ok
              exact .red_deref b ofs ty₁ ty m
          | Vundef =>
              simpa [step_expr, is_val] using
                (not_invert_ok ge e w
                  (k := kind.LV) (a := expr.Ederef (.Eval .Vundef ty₁) ty)
                  (m := m) (by simp [invert_expr_prop]))
          | Vint n =>
              simpa [step_expr, is_val] using
                (not_invert_ok ge e w
                  (k := kind.LV) (a := expr.Ederef (.Eval (.Vint n) ty₁) ty)
                  (m := m) (by simp [invert_expr_prop]))
          | Vlong n =>
              simpa [step_expr, is_val] using
                (not_invert_ok ge e w
                  (k := kind.LV) (a := expr.Ederef (.Eval (.Vlong n) ty₁) ty)
                  (m := m) (by simp [invert_expr_prop]))
          | Vfloat f =>
              simpa [step_expr, is_val] using
                (not_invert_ok ge e w
                  (k := kind.LV) (a := expr.Ederef (.Eval (.Vfloat f) ty₁) ty)
                  (m := m) (by simp [invert_expr_prop]))
          | Vsingle f =>
              simpa [step_expr, is_val] using
                (not_invert_ok ge e w
                  (k := kind.LV) (a := expr.Ederef (.Eval (.Vsingle f) ty₁) ty)
                  (m := m) (by simp [invert_expr_prop]))

private theorem step_addrof_sound (l : expr) (ty : Ctypes.type)
    (hl : ∀ k m, reducts_ok ge e w k l m
      (step_expr ge do_external_function do_inline_assembly e w k l m)) :
    ∀ k m, reducts_ok ge e w k (.Eaddrof l ty) m
      (step_expr ge do_external_function do_inline_assembly e w k
        (.Eaddrof l ty) m) := by
  intro k m
  cases k with
  | LV =>
      simpa [step_expr] using
        (wrong_kind_ok ge e w (k := kind.LV)
          (a := expr.Eaddrof l ty) (m := m) (by simp [expr_kind]))
  | RV =>
      cases hloc : is_loc l with
      | none =>
          simpa [step_expr, hloc] using
            (incontext_ok ge e w (hl .LV m) rfl
              (.ctx_addrof .LV id ty (.ctx_top .LV)) hloc)
      | some p =>
          rcases p with ⟨b, ofs, bf, ty₁⟩
          have ha := is_loc_inv hloc
          subst l
          cases bf with
          | Full =>
              apply topred_ok
              exact ⟨.red_addrof b ofs ty₁ ty m,
                w, .possible_trace_nil w⟩
          | Bits sz sg pos width =>
              simpa [step_expr, is_loc] using
                (not_invert_ok ge e w
                  (k := kind.RV)
                  (a := expr.Eaddrof (.Eloc b ofs (.Bits sz sg pos width) ty₁) ty)
                  (m := m) (by simp [invert_expr_prop]))

private theorem step_evalof_sound (l : expr) (ty : Ctypes.type)
    (hl : ∀ k m, reducts_ok ge e w k l m
      (step_expr ge do_external_function do_inline_assembly e w k l m)) :
    ∀ k m, reducts_ok ge e w k (.Evalof l ty) m
      (step_expr ge do_external_function do_inline_assembly e w k
        (.Evalof l ty) m) := by
  intro k m
  cases k with
  | LV =>
      simpa [step_expr] using
        (wrong_kind_ok ge e w (k := kind.LV)
          (a := expr.Evalof l ty) (m := m) (by simp [expr_kind]))
  | RV =>
      cases hloc : is_loc l with
      | none =>
          simpa [step_expr, hloc] using
            (incontext_ok ge e w (hl .LV m) rfl
              (.ctx_rvalof .LV id ty (.ctx_top .LV)) hloc)
      | some p =>
          rcases p with ⟨b, ofs, bf, ty'⟩
          have ha := is_loc_inv hloc
          subst l
          by_cases ht : ty = ty'
          · subst ty'
            cases hd : do_deref_loc ge w ty m b ofs bf with
            | none =>
                simpa [step_expr, is_loc, check_or_stuck,
                    option_or_stuck, hd] using
                  (not_invert_ok ge e w
                    (k := kind.RV)
                    (a := expr.Evalof (.Eloc b ofs bf ty) ty) (m := m)
                    (by
                      simp only [invert_expr_prop, true_and]
                      rintro ⟨t, v, w', hderef, htrace⟩
                      rw [do_deref_loc_complete ge hderef htrace] at hd
                      contradiction))
            | some result =>
                rcases result with ⟨w', t, v⟩
                obtain ⟨hderef, htrace⟩ := do_deref_loc_sound ge hd
                simpa [step_expr, is_loc, check_or_stuck,
                    option_or_stuck, hd] using
                  (topred_ok ge e w
                    (k := kind.RV)
                    (a := expr.Evalof (.Eloc b ofs bf ty) ty) (m := m)
                    (rd := reduction.Rred "red_rvalof" (.Eval v ty) m t)
                    ⟨.red_rvalof b ofs bf ty m t v hderef, w', htrace⟩)
          · simpa [step_expr, is_loc, check_or_stuck, ht] using
              (not_invert_ok ge e w
                (k := kind.RV)
                (a := expr.Evalof (.Eloc b ofs bf ty') ty) (m := m)
                (by simp [invert_expr_prop, Ne.symm ht]))

private theorem step_field_sound (l : expr) (f : Ident) (ty : Ctypes.type)
    (hl : ∀ k m, reducts_ok ge e w k l m
      (step_expr ge do_external_function do_inline_assembly e w k l m)) :
    ∀ k m, reducts_ok ge e w k (.Efield l f ty) m
      (step_expr ge do_external_function do_inline_assembly e w k
        (.Efield l f ty) m) := by
  intro k m
  cases k with
  | RV =>
      simpa [step_expr] using
        (wrong_kind_ok ge e w (k := kind.RV)
          (a := expr.Efield l f ty) (m := m) (by simp [expr_kind]))
  | LV =>
      cases hv : is_val l with
      | none =>
          simpa [step_expr, hv] using
            (incontext_ok ge e w (hl .RV m) rfl
              (.ctx_field .RV id f ty (.ctx_top .RV)) hv)
      | some vt =>
          rcases vt with ⟨v, ty₁⟩
          have ha := is_val_inv hv
          subst l
          cases v with
          | Vptr b ofs =>
              cases ty₁ with
              | Tstruct id a =>
                  cases hco : PTree.get id ge.genv_cenv with
                  | none =>
                      simpa [step_expr, is_val, option_or_stuck, hco] using
                        (not_invert_ok ge e w
                          (k := kind.LV)
                          (a := expr.Efield
                            (.Eval (.Vptr b ofs) (.Tstruct id a)) f ty)
                          (m := m) (by simp [invert_expr_prop, hco]))
                  | some co =>
                      cases hoff : field_offset ge.genv_cenv f co.co_members with
                      | error msg =>
                          simpa [step_expr, is_val, option_or_stuck, hco, hoff] using
                            (not_invert_ok ge e w
                              (k := kind.LV)
                              (a := expr.Efield
                                (.Eval (.Vptr b ofs) (.Tstruct id a)) f ty)
                              (m := m)
                              (by simp [invert_expr_prop, hco, hoff]))
                      | ok p =>
                          rcases p with ⟨delta, bf⟩
                          simpa [step_expr, is_val, option_or_stuck, hco, hoff] using
                            (topred_ok ge e w
                              (k := kind.LV)
                              (a := expr.Efield
                                (.Eval (.Vptr b ofs) (.Tstruct id a)) f ty)
                              (m := m)
                              (rd := reduction.Lred "red_field_struct"
                                (.Eloc b (POfs.add ofs (POfs.repr delta)) bf ty) m)
                              (.red_field_struct b ofs id co a f ty m delta bf
                                hco hoff))
              | Tunion id a =>
                  cases hco : PTree.get id ge.genv_cenv with
                  | none =>
                      simpa [step_expr, is_val, option_or_stuck, hco] using
                        (not_invert_ok ge e w
                          (k := kind.LV)
                          (a := expr.Efield
                            (.Eval (.Vptr b ofs) (.Tunion id a)) f ty)
                          (m := m) (by simp [invert_expr_prop, hco]))
                  | some co =>
                      cases hoff : union_field_offset ge.genv_cenv f co.co_members with
                      | error msg =>
                          simpa [step_expr, is_val, option_or_stuck, hco, hoff] using
                            (not_invert_ok ge e w
                              (k := kind.LV)
                              (a := expr.Efield
                                (.Eval (.Vptr b ofs) (.Tunion id a)) f ty)
                              (m := m)
                              (by simp [invert_expr_prop, hco, hoff]))
                      | ok p =>
                          rcases p with ⟨delta, bf⟩
                          simpa [step_expr, is_val, option_or_stuck, hco, hoff] using
                            (topred_ok ge e w
                              (k := kind.LV)
                              (a := expr.Efield
                                (.Eval (.Vptr b ofs) (.Tunion id a)) f ty)
                              (m := m)
                              (rd := reduction.Lred "red_field_union"
                                (.Eloc b (POfs.add ofs (POfs.repr delta)) bf ty) m)
                              (.red_field_union b ofs id co a f ty m delta bf
                                hco hoff))
              | Tvoid =>
                  simpa [step_expr, is_val] using
                    (not_invert_ok ge e w (k := kind.LV) (m := m)
                      (by simp [invert_expr_prop]))
              | Tint sz sg a =>
                  simpa [step_expr, is_val] using
                    (not_invert_ok ge e w (k := kind.LV) (m := m)
                      (by simp [invert_expr_prop]))
              | Tlong sg a =>
                  simpa [step_expr, is_val] using
                    (not_invert_ok ge e w (k := kind.LV) (m := m)
                      (by simp [invert_expr_prop]))
              | Tfloat sz a =>
                  simpa [step_expr, is_val] using
                    (not_invert_ok ge e w (k := kind.LV) (m := m)
                      (by simp [invert_expr_prop]))
              | Tpointer elt a =>
                  simpa [step_expr, is_val] using
                    (not_invert_ok ge e w (k := kind.LV) (m := m)
                      (by simp [invert_expr_prop]))
              | Tarray elt size a =>
                  simpa [step_expr, is_val] using
                    (not_invert_ok ge e w (k := kind.LV) (m := m)
                      (by simp [invert_expr_prop]))
              | Tfunction args res cc =>
                  simpa [step_expr, is_val] using
                    (not_invert_ok ge e w
                      (k := kind.LV) (m := m)
                      (by simp [invert_expr_prop]))
          | Vundef =>
              simpa [step_expr, is_val] using
                (not_invert_ok ge e w (k := kind.LV) (m := m)
                  (by simp [invert_expr_prop]))
          | Vint n =>
              simpa [step_expr, is_val] using
                (not_invert_ok ge e w (k := kind.LV) (m := m)
                  (by simp [invert_expr_prop]))
          | Vlong n =>
              simpa [step_expr, is_val] using
                (not_invert_ok ge e w (k := kind.LV) (m := m)
                  (by simp [invert_expr_prop]))
          | Vfloat x =>
              simpa [step_expr, is_val] using
                (not_invert_ok ge e w (k := kind.LV) (m := m)
                  (by simp [invert_expr_prop]))
          | Vsingle x =>
              simpa [step_expr, is_val] using
                (not_invert_ok ge e w
                  (k := kind.LV) (m := m)
                  (by simp [invert_expr_prop]))

private theorem step_assign_sound (l r : expr) (ty : Ctypes.type)
    (hl : ∀ k m, reducts_ok ge e w k l m
      (step_expr ge do_external_function do_inline_assembly e w k l m))
    (hr : ∀ k m, reducts_ok ge e w k r m
      (step_expr ge do_external_function do_inline_assembly e w k r m)) :
    ∀ k m, reducts_ok ge e w k (.Eassign l r ty) m
      (step_expr ge do_external_function do_inline_assembly e w k
        (.Eassign l r ty) m) := by
  intro k m
  cases k with
  | LV =>
      simpa [step_expr] using
        (wrong_kind_ok ge e w (k := kind.LV)
          (a := expr.Eassign l r ty) (m := m) (by simp [expr_kind]))
  | RV =>
      cases hloc : is_loc l with
      | none =>
          simpa [step_expr, hloc] using
            (incontext2_ok ge e w (hl .LV m) (hr .RV m) rfl rfl
              (.ctx_assign_left .LV id r ty (.ctx_top .LV))
              (.ctx_assign_right .RV id l ty (.ctx_top .RV))
              (Or.inl hloc))
      | some ploc =>
          cases hv : is_val r with
          | none =>
              simpa [step_expr, hloc, hv] using
                (incontext2_ok ge e w (hl .LV m) (hr .RV m) rfl rfl
                  (.ctx_assign_left .LV id r ty (.ctx_top .LV))
                  (.ctx_assign_right .RV id l ty (.ctx_top .RV))
                  (Or.inr hv))
          | some pval =>
              rcases ploc with ⟨b, ofs, bf, ty₁⟩
              rcases pval with ⟨v₂, ty₂⟩
              have hal := is_loc_inv hloc
              have har := is_val_inv hv
              subst l
              subst r
              by_cases ht : ty₁ = ty
              · subst ty
                cases hc : sem_cast v₂ ty₂ ty₁ m with
                | none =>
                    simpa [step_expr, is_loc, is_val, check_or_stuck,
                        option_or_stuck, hc] using
                      (not_invert_ok ge e w
                        (k := kind.RV)
                        (a := expr.Eassign (.Eloc b ofs bf ty₁)
                          (.Eval v₂ ty₂) ty₁) (m := m)
                        (by simp [invert_expr_prop, hc]))
                | some v =>
                    cases ha : do_assign_loc ge w ty₁ m b ofs bf v with
                    | none =>
                        simpa [step_expr, is_loc, is_val, check_or_stuck,
                            option_or_stuck, hc, ha] using
                          (not_invert_ok ge e w
                            (k := kind.RV)
                            (a := expr.Eassign (.Eloc b ofs bf ty₁)
                              (.Eval v₂ ty₂) ty₁) (m := m)
                            (by
                              intro hi
                              rcases hi with
                                ⟨v₀, m', v', t, w', _, hcast, hassign, htrace⟩
                              rw [hc] at hcast
                              cases hcast
                              rw [do_assign_loc_complete ge hassign htrace] at ha
                              contradiction))
                    | some result =>
                        rcases result with ⟨w', t, m', v'⟩
                        obtain ⟨hassign, htrace⟩ := do_assign_loc_sound ge ha
                        simpa [step_expr, is_loc, is_val, check_or_stuck,
                            option_or_stuck, hc, ha] using
                          (topred_ok ge e w
                            (k := kind.RV)
                            (a := expr.Eassign (.Eloc b ofs bf ty₁)
                              (.Eval v₂ ty₂) ty₁) (m := m)
                            (rd := reduction.Rred "red_assign"
                              (.Eval v' ty₁) m' t)
                            ⟨.red_assign b ofs ty₁ bf v₂ ty₂ m v t m' v'
                                hc hassign,
                              w', htrace⟩)
              · simpa [step_expr, is_loc, is_val, check_or_stuck, ht] using
                  (not_invert_ok ge e w
                    (k := kind.RV)
                    (a := expr.Eassign (.Eloc b ofs bf ty₁)
                      (.Eval v₂ ty₂) ty) (m := m)
                    (by simp [invert_expr_prop, Ne.symm ht]))

private theorem step_assignop_sound (op : binary_operation) (l r : expr)
    (tyres ty : Ctypes.type)
    (hl : ∀ k m, reducts_ok ge e w k l m
      (step_expr ge do_external_function do_inline_assembly e w k l m))
    (hr : ∀ k m, reducts_ok ge e w k r m
      (step_expr ge do_external_function do_inline_assembly e w k r m)) :
    ∀ k m, reducts_ok ge e w k (.Eassignop op l r tyres ty) m
      (step_expr ge do_external_function do_inline_assembly e w k
        (.Eassignop op l r tyres ty) m) := by
  intro k m
  cases k with
  | LV =>
      simpa [step_expr] using
        (wrong_kind_ok ge e w (k := kind.LV)
          (a := expr.Eassignop op l r tyres ty) (m := m)
          (by simp [expr_kind]))
  | RV =>
      cases hloc : is_loc l with
      | none =>
          simpa [step_expr, hloc] using
            (incontext2_ok ge e w (hl .LV m) (hr .RV m) rfl rfl
              (.ctx_assignop_left .LV id op r tyres ty (.ctx_top .LV))
              (.ctx_assignop_right .RV id op l tyres ty (.ctx_top .RV))
              (Or.inl hloc))
      | some ploc =>
          cases hv : is_val r with
          | none =>
              simpa [step_expr, hloc, hv] using
                (incontext2_ok ge e w (hl .LV m) (hr .RV m) rfl rfl
                  (.ctx_assignop_left .LV id op r tyres ty (.ctx_top .LV))
                  (.ctx_assignop_right .RV id op l tyres ty (.ctx_top .RV))
                  (Or.inr hv))
          | some pval =>
              rcases ploc with ⟨b, ofs, bf, ty₁⟩
              rcases pval with ⟨v₂, ty₂⟩
              have hal := is_loc_inv hloc
              have har := is_val_inv hv
              subst l
              subst r
              by_cases ht : ty₁ = ty
              · subst ty
                cases hd : do_deref_loc ge w ty₁ m b ofs bf with
                | none =>
                    simpa [step_expr, is_loc, is_val, check_or_stuck,
                        option_or_stuck, hd] using
                      (not_invert_ok ge e w
                        (k := kind.RV)
                        (a := expr.Eassignop op (.Eloc b ofs bf ty₁)
                          (.Eval v₂ ty₂) tyres ty₁) (m := m)
                        (by
                          intro hi
                          rcases hi with ⟨t, v₁, w', _, hderef, htrace⟩
                          rw [do_deref_loc_complete ge hderef htrace] at hd
                          contradiction))
                | some result =>
                    rcases result with ⟨w', t, v₁⟩
                    obtain ⟨hderef, htrace⟩ := do_deref_loc_sound ge hd
                    let r' := expr.Eassign (.Eloc b ofs bf ty₁)
                      (.Ebinop op (.Eval v₁ ty₁) (.Eval v₂ ty₂) tyres) ty₁
                    simpa [step_expr, is_loc, is_val, check_or_stuck,
                        option_or_stuck, hd, r'] using
                      (topred_ok ge e w
                        (k := kind.RV)
                        (a := expr.Eassignop op (.Eloc b ofs bf ty₁)
                          (.Eval v₂ ty₂) tyres ty₁) (m := m)
                        (rd := reduction.Rred "red_assignop" r' m t)
                        ⟨.red_assignop op b ofs ty₁ bf v₂ ty₂ tyres m t v₁
                            hderef,
                          w', htrace⟩)
              · simpa [step_expr, is_loc, is_val, check_or_stuck, ht] using
                  (not_invert_ok ge e w
                    (k := kind.RV)
                    (a := expr.Eassignop op (.Eloc b ofs bf ty₁)
                      (.Eval v₂ ty₂) tyres ty) (m := m)
                    (by simp [invert_expr_prop, Ne.symm ht]))

private theorem step_postincr_sound (idc : incr_or_decr) (l : expr)
    (ty : Ctypes.type)
    (hl : ∀ k m, reducts_ok ge e w k l m
      (step_expr ge do_external_function do_inline_assembly e w k l m)) :
    ∀ k m, reducts_ok ge e w k (.Epostincr idc l ty) m
      (step_expr ge do_external_function do_inline_assembly e w k
        (.Epostincr idc l ty) m) := by
  intro k m
  cases k with
  | LV =>
      simpa [step_expr] using
        (wrong_kind_ok ge e w (k := kind.LV)
          (a := expr.Epostincr idc l ty) (m := m) (by simp [expr_kind]))
  | RV =>
      cases hloc : is_loc l with
      | none =>
          simpa [step_expr, hloc] using
            (incontext_ok ge e w (hl .LV m) rfl
              (.ctx_postincr .LV id idc ty (.ctx_top .LV)) hloc)
      | some ploc =>
          rcases ploc with ⟨b, ofs, bf, ty₁⟩
          have hal := is_loc_inv hloc
          subst l
          by_cases ht : ty₁ = ty
          · subst ty
            cases hd : do_deref_loc ge w ty₁ m b ofs bf with
            | none =>
                simpa [step_expr, is_loc, check_or_stuck,
                    option_or_stuck, hd] using
                  (not_invert_ok ge e w
                    (k := kind.RV)
                    (a := expr.Epostincr idc (.Eloc b ofs bf ty₁) ty₁)
                    (m := m)
                    (by
                      intro hi
                      rcases hi with ⟨t, v₁, w', _, hderef, htrace⟩
                      rw [do_deref_loc_complete ge hderef htrace] at hd
                      contradiction))
            | some result =>
                rcases result with ⟨w', t, v₁⟩
                obtain ⟨hderef, htrace⟩ := do_deref_loc_sound ge hd
                let op := match idc with
                  | .Incr => binary_operation.Oadd
                  | .Decr => binary_operation.Osub
                let r' := expr.Ecomma
                  (.Eassign (.Eloc b ofs bf ty₁)
                    (.Ebinop op (.Eval v₁ ty₁)
                      (.Eval (.Vint I32.one) type_int32s)
                      (incrdecr_type ty₁)) ty₁)
                  (.Eval v₁ ty₁) ty₁
                have hred : rred ge
                    (.Epostincr idc (.Eloc b ofs bf ty₁) ty₁) m t r' m := by
                  exact .red_postincr idc b ofs ty₁ bf m t v₁ op hderef rfl
                simpa [step_expr, is_loc, check_or_stuck,
                    option_or_stuck, hd, op, r'] using
                  (topred_ok ge e w
                    (k := kind.RV)
                    (a := expr.Epostincr idc (.Eloc b ofs bf ty₁) ty₁)
                    (m := m) (rd := reduction.Rred "red_postincr" r' m t)
                    ⟨hred, w', htrace⟩)
          · simpa [step_expr, is_loc, check_or_stuck, ht] using
              (not_invert_ok ge e w
                (k := kind.RV)
                (a := expr.Epostincr idc (.Eloc b ofs bf ty₁) ty)
                (m := m) (by simp [invert_expr_prop, Ne.symm ht]))

private theorem step_call_sound (r₁ : expr) (rargs : exprlist)
    (ty : Ctypes.type)
    (hr₁ : ∀ k m, reducts_ok ge e w k r₁ m
      (step_expr ge do_external_function do_inline_assembly e w k r₁ m))
    (hargs : ∀ m, list_reducts_ok ge e w rargs m
      (step_exprlist ge do_external_function do_inline_assembly e w rargs m)) :
    ∀ k m, reducts_ok ge e w k (.Ecall r₁ rargs ty) m
      (step_expr ge do_external_function do_inline_assembly e w k
        (.Ecall r₁ rargs ty) m) := by
  intro k m
  cases k with
  | LV =>
      simpa [step_expr] using
        (wrong_kind_ok ge e w (k := kind.LV)
          (a := expr.Ecall r₁ rargs ty) (m := m) (by simp [expr_kind]))
  | RV =>
      cases hv : is_val r₁ with
      | none =>
          simpa [step_expr, hv] using
            (incontext2_list_ok ge e w (hr₁ .RV m) (hargs m) (Or.inl hv))
      | some pval =>
          cases hvl : is_val_list rargs with
          | none =>
              simpa [step_expr, hv, hvl] using
                (incontext2_list_ok ge e w
                  (hr₁ .RV m) (hargs m) (Or.inr hvl))
          | some vtl =>
              rcases pval with ⟨vf, tyf⟩
              have har := is_val_inv hv
              subst r₁
              have hall := is_val_list_all_values hvl
              cases hclass : classify_fun tyf with
              | fun_default =>
                  simpa [step_expr, is_val, hvl, hclass] using
                    (not_invert_ok ge e w
                      (k := kind.RV)
                      (a := expr.Ecall (.Eval vf tyf) rargs ty) (m := m)
                      (by
                        intro hi
                        obtain ⟨tyargs, tyres, cconv, fd, vl,
                          hc, _⟩ := hi hall
                        rw [hclass] at hc
                        contradiction))
              | fun_case_f tyargs tyres cconv =>
                  cases hfind : Genv.find_funct ge.genv_genv vf with
                  | none =>
                      simpa [step_expr, is_val, hvl, hclass,
                          option_or_stuck, hfind] using
                        (not_invert_ok ge e w
                          (k := kind.RV)
                          (a := expr.Ecall (.Eval vf tyf) rargs ty) (m := m)
                          (by
                            intro hi
                            obtain ⟨tyargs', tyres', cconv', fd, vl,
                              hc, hf, _⟩ := hi hall
                            rw [hclass] at hc
                            cases hc
                            rw [hfind] at hf
                            contradiction))
                  | some fd =>
                      cases hcast : sem_cast_arguments vtl tyargs m with
                      | none =>
                          simpa [step_expr, is_val, hvl, hclass,
                              option_or_stuck, hfind, hcast] using
                            (not_invert_ok ge e w
                              (k := kind.RV)
                              (a := expr.Ecall (.Eval vf tyf) rargs ty) (m := m)
                              (by
                                intro hi
                                obtain ⟨tyargs', tyres', cconv', fd', vl,
                                  hc, hf, hca, _⟩ := hi hall
                                rw [hclass] at hc
                                cases hc
                                rw [hfind] at hf
                                cases hf
                                obtain ⟨vtl', hv', hs'⟩ :=
                                  sem_cast_arguments_complete hca
                                rw [hvl] at hv'
                                cases hv'
                                rw [hs'] at hcast
                                contradiction))
                      | some vargs =>
                          by_cases htype : type_of_fundef fd =
                              .Tfunction tyargs tyres cconv
                          · have hca : cast_arguments m rargs tyargs vargs :=
                              sem_cast_arguments_sound hvl hcast
                            simpa [step_expr, is_val, hvl, hclass,
                                option_or_stuck, hfind, hcast,
                                check_or_stuck, htype] using
                              (topred_ok ge e w
                                (k := kind.RV)
                                (a := expr.Ecall (.Eval vf tyf) rargs ty) (m := m)
                                (rd := reduction.Callred "red_call" fd vargs ty m)
                                ⟨.red_call vf tyf m tyargs tyres cconv rargs ty fd
                                    vargs hfind hca htype hclass,
                                  rfl⟩)
                          · simpa [step_expr, is_val, hvl, hclass,
                              option_or_stuck, hfind, hcast,
                              check_or_stuck, htype] using
                            (not_invert_ok ge e w
                              (k := kind.RV)
                              (a := expr.Ecall (.Eval vf tyf) rargs ty) (m := m)
                              (by
                                intro hi
                                obtain ⟨tyargs', tyres', cconv', fd', vl,
                                  hc, hf, _, ht⟩ := hi hall
                                rw [hclass] at hc
                                cases hc
                                rw [hfind] at hf
                                cases hf
                                exact htype ht))

include do_external_function_sound do_external_function_complete
  do_inline_assembly_sound do_inline_assembly_complete in
private theorem step_builtin_sound (ef : ExternalFunction)
    (tyargs : List Ctypes.type) (rargs : exprlist) (ty : Ctypes.type)
    (hargs : ∀ m, list_reducts_ok ge e w rargs m
      (step_exprlist ge do_external_function do_inline_assembly e w rargs m)) :
    ∀ k m, reducts_ok ge e w k (.Ebuiltin ef tyargs rargs ty) m
      (step_expr ge do_external_function do_inline_assembly e w k
        (.Ebuiltin ef tyargs rargs ty) m) := by
  intro k m
  cases k with
  | LV =>
      simpa [step_expr] using
        (wrong_kind_ok ge e w (k := kind.LV)
          (a := expr.Ebuiltin ef tyargs rargs ty) (m := m)
          (by simp [expr_kind]))
  | RV =>
      cases hvl : is_val_list rargs with
      | none =>
          simpa [step_expr, hvl] using
            (incontext_list_ok ge e w (hargs m) hvl)
      | some vtl =>
          have hall := is_val_list_all_values hvl
          cases hcast : sem_cast_arguments vtl tyargs m with
          | none =>
              simpa [step_expr, hvl, option_or_stuck, hcast] using
                (not_invert_ok ge e w
                  (k := kind.RV)
                  (a := expr.Ebuiltin ef tyargs rargs ty) (m := m)
                  (by
                    intro hi
                    obtain ⟨vargs, t, vres, m', w', hca, _, _⟩ := hi hall
                    obtain ⟨vtl', hv', hs'⟩ :=
                      sem_cast_arguments_complete hca
                    rw [hvl] at hv'
                    cases hv'
                    rw [hs'] at hcast
                    contradiction))
          | some vargs =>
              cases hext : do_external ge do_external_function
                  do_inline_assembly ef w vargs m with
              | none =>
                  simpa [step_expr, hvl, option_or_stuck, hcast, hext] using
                    (not_invert_ok ge e w
                      (k := kind.RV)
                      (a := expr.Ebuiltin ef tyargs rargs ty) (m := m)
                      (by
                        intro hi
                        obtain ⟨vargs', t, vres, m', w', hca, hcall,
                          htrace⟩ := hi hall
                        obtain ⟨vtl', hv', hs'⟩ :=
                          sem_cast_arguments_complete hca
                        rw [hvl] at hv'
                        cases hv'
                        rw [hcast] at hs'
                        cases hs'
                        rw [do_ef_external_complete ge do_external_function
                          do_inline_assembly do_external_function_complete
                          do_inline_assembly_complete hcall htrace] at hext
                        contradiction))
              | some result =>
                  rcases result with ⟨w', t, vres, m'⟩
                  obtain ⟨hcall, htrace⟩ := do_ef_external_sound ge
                    do_external_function do_inline_assembly
                    do_external_function_sound do_inline_assembly_sound hext
                  have hca : cast_arguments m rargs tyargs vargs :=
                    sem_cast_arguments_sound hvl hcast
                  simpa [step_expr, hvl, option_or_stuck, hcast, hext] using
                    (topred_ok ge e w
                      (k := kind.RV)
                      (a := expr.Ebuiltin ef tyargs rargs ty) (m := m)
                      (rd := reduction.Rred "red_builtin" (.Eval vres ty) m' t)
                      ⟨.red_builtin ef tyargs rargs ty m vargs t vres m'
                          hca hcall,
                        w', htrace⟩)

include do_external_function_sound do_external_function_complete
  do_inline_assembly_sound do_inline_assembly_complete in
theorem step_expr_sound (a : expr) : ∀ k m,
    reducts_ok ge e w k a m
      (step_expr ge do_external_function do_inline_assembly e w k a m) := by
  exact @expr.rec
    (motive_1 := fun a => ∀ k m,
      reducts_ok ge e w k a m
        (step_expr ge do_external_function do_inline_assembly e w k a m))
    (motive_2 := fun al => ∀ m,
      list_reducts_ok ge e w al m
        (step_exprlist ge do_external_function do_inline_assembly e w al m))
    (fun v ty => step_eval_sound ge do_external_function
      do_inline_assembly e w v ty)
    (fun x ty => step_var_sound ge do_external_function
      do_inline_assembly e w x ty)
    (fun l f ty ih => step_field_sound ge do_external_function
      do_inline_assembly e w l f ty ih)
    (fun l ty ih => step_evalof_sound ge do_external_function
      do_inline_assembly e w l ty ih)
    (fun r ty ih => step_deref_sound ge do_external_function
      do_inline_assembly e w r ty ih)
    (fun l ty ih => step_addrof_sound ge do_external_function
      do_inline_assembly e w l ty ih)
    (fun op r ty ih => step_unop_sound ge do_external_function
      do_inline_assembly e w op r ty ih)
    (fun op r₁ r₂ ty ih₁ ih₂ => step_binop_sound ge
      do_external_function do_inline_assembly e w op r₁ r₂ ty ih₁ ih₂)
    (fun r ty ih => step_cast_sound ge do_external_function
      do_inline_assembly e w r ty ih)
    (fun r₁ r₂ ty ih₁ _ => step_seqand_sound ge do_external_function
      do_inline_assembly e w r₁ r₂ ty ih₁)
    (fun r₁ r₂ ty ih₁ _ => step_seqor_sound ge do_external_function
      do_inline_assembly e w r₁ r₂ ty ih₁)
    (fun r₁ r₂ r₃ ty ih₁ _ _ => step_condition_sound ge
      do_external_function do_inline_assembly e w r₁ r₂ r₃ ty ih₁)
    (fun ty' ty => step_sizeof_sound ge do_external_function
      do_inline_assembly e w ty' ty)
    (fun ty' ty => step_alignof_sound ge do_external_function
      do_inline_assembly e w ty' ty)
    (fun l r ty ihl ihr => step_assign_sound ge do_external_function
      do_inline_assembly e w l r ty ihl ihr)
    (fun op l r tyres ty ihl ihr => step_assignop_sound ge
      do_external_function do_inline_assembly e w op l r tyres ty ihl ihr)
    (fun idc l ty ih => step_postincr_sound ge do_external_function
      do_inline_assembly e w idc l ty ih)
    (fun r₁ r₂ ty ih₁ _ => step_comma_sound ge do_external_function
      do_inline_assembly e w r₁ r₂ ty ih₁)
    (fun r₁ rargs ty ih₁ ihargs => step_call_sound ge
      do_external_function do_inline_assembly e w r₁ rargs ty ih₁ ihargs)
    (fun ef tyargs rargs ty ihargs => step_builtin_sound ge
      do_external_function do_inline_assembly do_external_function_sound
      do_external_function_complete do_inline_assembly_sound
      do_inline_assembly_complete e w ef tyargs rargs ty ihargs)
    (fun b ofs bf ty => step_loc_sound ge do_external_function
      do_inline_assembly e w b ofs bf ty)
    (fun r tycast ty ih => step_paren_sound ge do_external_function
      do_inline_assembly e w r tycast ty ih)
    (step_enil_sound ge do_external_function do_inline_assembly e w)
    (fun r₁ rl ih₁ ihl => step_econs_sound ge do_external_function
      do_inline_assembly e w r₁ rl ih₁ ihl)
    a

include do_external_function_sound do_external_function_complete
  do_inline_assembly_sound do_inline_assembly_complete in
theorem step_exprlist_sound (al : exprlist) : ∀ m,
    list_reducts_ok ge e w al m
      (step_exprlist ge do_external_function do_inline_assembly e w al m) := by
  exact @exprlist.rec
    (motive_1 := fun a => ∀ k m,
      reducts_ok ge e w k a m
        (step_expr ge do_external_function do_inline_assembly e w k a m))
    (motive_2 := fun al => ∀ m,
      list_reducts_ok ge e w al m
        (step_exprlist ge do_external_function do_inline_assembly e w al m))
    (fun v ty => step_eval_sound ge do_external_function
      do_inline_assembly e w v ty)
    (fun x ty => step_var_sound ge do_external_function
      do_inline_assembly e w x ty)
    (fun l f ty ih => step_field_sound ge do_external_function
      do_inline_assembly e w l f ty ih)
    (fun l ty ih => step_evalof_sound ge do_external_function
      do_inline_assembly e w l ty ih)
    (fun r ty ih => step_deref_sound ge do_external_function
      do_inline_assembly e w r ty ih)
    (fun l ty ih => step_addrof_sound ge do_external_function
      do_inline_assembly e w l ty ih)
    (fun op r ty ih => step_unop_sound ge do_external_function
      do_inline_assembly e w op r ty ih)
    (fun op r₁ r₂ ty ih₁ ih₂ => step_binop_sound ge
      do_external_function do_inline_assembly e w op r₁ r₂ ty ih₁ ih₂)
    (fun r ty ih => step_cast_sound ge do_external_function
      do_inline_assembly e w r ty ih)
    (fun r₁ r₂ ty ih₁ _ => step_seqand_sound ge do_external_function
      do_inline_assembly e w r₁ r₂ ty ih₁)
    (fun r₁ r₂ ty ih₁ _ => step_seqor_sound ge do_external_function
      do_inline_assembly e w r₁ r₂ ty ih₁)
    (fun r₁ r₂ r₃ ty ih₁ _ _ => step_condition_sound ge
      do_external_function do_inline_assembly e w r₁ r₂ r₃ ty ih₁)
    (fun ty' ty => step_sizeof_sound ge do_external_function
      do_inline_assembly e w ty' ty)
    (fun ty' ty => step_alignof_sound ge do_external_function
      do_inline_assembly e w ty' ty)
    (fun l r ty ihl ihr => step_assign_sound ge do_external_function
      do_inline_assembly e w l r ty ihl ihr)
    (fun op l r tyres ty ihl ihr => step_assignop_sound ge
      do_external_function do_inline_assembly e w op l r tyres ty ihl ihr)
    (fun idc l ty ih => step_postincr_sound ge do_external_function
      do_inline_assembly e w idc l ty ih)
    (fun r₁ r₂ ty ih₁ _ => step_comma_sound ge do_external_function
      do_inline_assembly e w r₁ r₂ ty ih₁)
    (fun r₁ rargs ty ih₁ ihargs => step_call_sound ge
      do_external_function do_inline_assembly e w r₁ rargs ty ih₁ ihargs)
    (fun ef tyargs rargs ty ihargs => step_builtin_sound ge
      do_external_function do_inline_assembly do_external_function_sound
      do_external_function_complete do_inline_assembly_sound
      do_inline_assembly_complete e w ef tyargs rargs ty ihargs)
    (fun b ofs bf ty => step_loc_sound ge do_external_function
      do_inline_assembly e w b ofs bf ty)
    (fun r tycast ty ih => step_paren_sound ge do_external_function
      do_inline_assembly e w r tycast ty ih)
    (step_enil_sound ge do_external_function do_inline_assembly e w)
    (fun r₁ rl ih₁ ihl => step_econs_sound ge do_external_function
      do_inline_assembly e w r₁ rl ih₁ ihl)
    al

omit [ExternalCalls] in
theorem step_exprlist_val_list (m : Mem) (al : exprlist)
    (h : is_val_list al ≠ none) :
    step_exprlist ge do_external_function do_inline_assembly e w al m = [] := by
  cases hvals : is_val_list al with
  | none => exact False.elim (h hvals)
  | some vtl =>
      induction vtl generalizing al with
      | nil =>
          cases al with
          | Enil => rfl
          | Econs a al =>
              cases hv : is_val a with
              | none => simp [is_val_list, hv] at hvals
              | some vt =>
                  cases ht : is_val_list al <;>
                    simp [is_val_list, hv, ht] at hvals
      | cons vt vtl ih =>
          cases al with
          | Enil => simp [is_val_list] at hvals
          | Econs a al =>
              cases hv : is_val a with
              | none => simp [is_val_list, hv] at hvals
              | some vt' =>
                  cases ht : is_val_list al with
                  | none => simp [is_val_list, hv, ht] at hvals
                  | some vtl' =>
                      simp [is_val_list, hv, ht] at hvals
                      rcases hvals with ⟨hhead, htail⟩
                      rw [hhead] at hv
                      rw [htail] at ht
                      rcases vt with ⟨v, ty⟩
                      rw [is_val_inv hv]
                      have hi := ih al (by simp [ht]) ht
                      simp [step_exprlist, step_expr, incontext2,
                        incontext, hi]

omit [ExternalCalls] in
theorem lred_topred {l₁ l₂ : expr} {m₁ m₂ : Mem}
    (hred : lred ge e l₁ m₁ l₂ m₂) :
    ∃ rule, step_expr ge do_external_function do_inline_assembly e w
      .LV l₁ m₁ = topred (.Lred rule l₂ m₂) := by
  cases hred with
  | red_var_local x ty m b hget =>
      refine ⟨"red_var_local", ?_⟩
      simp [step_expr, hget, check_or_stuck]
  | red_var_global x ty m b hlocal hsymbol =>
      refine ⟨"red_var_global", ?_⟩
      simp [step_expr, hlocal, hsymbol, option_or_stuck]
  | red_deref b ofs ty₁ ty m =>
      refine ⟨"red_deref", ?_⟩
      simp [step_expr, is_val]
  | red_field_struct b ofs id co a f ty m delta bf hcomp hoffset =>
      refine ⟨"red_field_struct", ?_⟩
      simp [step_expr, is_val, hcomp, hoffset, option_or_stuck]
  | red_field_union b ofs id co a f ty m delta bf hcomp hoffset =>
      refine ⟨"red_field_union", ?_⟩
      simp [step_expr, is_val, hcomp, hoffset, option_or_stuck]

include do_external_function_complete do_inline_assembly_complete in
theorem rred_topred {w' : World} {r₁ r₂ : expr} {m₁ m₂ : Mem}
    {t : Trace} (hred : rred ge r₁ m₁ t r₂ m₂)
    (htrace : PossibleTrace w t w') :
    ∃ rule, step_expr ge do_external_function do_inline_assembly e w
      .RV r₁ m₁ = topred (.Rred rule r₂ m₂ t) := by
  cases hred with
  | red_rvalof b ofs bf ty m t v hderef =>
      refine ⟨"red_rvalof", ?_⟩
      have hd := do_deref_loc_complete ge hderef htrace
      simp [step_expr, is_loc, check_or_stuck, option_or_stuck, hd]
  | red_addrof b ofs ty₁ ty m =>
      cases htrace
      exact ⟨"red_addrof", by simp [step_expr, is_loc]⟩
  | red_unop op v₁ ty₁ ty m v hsem =>
      cases htrace
      exact ⟨"red_unop", by
        simp [step_expr, is_val, hsem, option_or_stuck]⟩
  | red_binop op v₁ ty₁ v₂ ty₂ ty m v hsem =>
      cases htrace
      exact ⟨"red_binop", by
        simp [step_expr, is_val, hsem, option_or_stuck]⟩
  | red_cast ty v₁ ty₁ m v hsem =>
      cases htrace
      exact ⟨"red_cast", by
        simp [step_expr, is_val, hsem, option_or_stuck]⟩
  | red_seqand_true v₁ ty₁ r₂ ty m hbool =>
      cases htrace
      exact ⟨"red_seqand_true", by
        simp [step_expr, is_val, hbool, option_or_stuck]⟩
  | red_seqand_false v₁ ty₁ r₂ ty m hbool =>
      cases htrace
      exact ⟨"red_seqand_false", by
        simp [step_expr, is_val, hbool, option_or_stuck]⟩
  | red_seqor_true v₁ ty₁ r₂ ty m hbool =>
      cases htrace
      exact ⟨"red_seqor_true", by
        simp [step_expr, is_val, hbool, option_or_stuck]⟩
  | red_seqor_false v₁ ty₁ r₂ ty m hbool =>
      cases htrace
      exact ⟨"red_seqor_false", by
        simp [step_expr, is_val, hbool, option_or_stuck]⟩
  | red_condition v₁ ty₁ r₁ r₂ ty b m hbool =>
      cases htrace
      exact ⟨"red_condition", by
        simp [step_expr, is_val, hbool, option_or_stuck]⟩
  | red_sizeof ty₁ ty m =>
      cases htrace
      exact ⟨"red_sizeof", rfl⟩
  | red_alignof ty₁ ty m =>
      cases htrace
      exact ⟨"red_alignof", rfl⟩
  | red_assign b ofs ty₁ bf v₂ ty₂ m v t m' v' hcast hassign =>
      refine ⟨"red_assign", ?_⟩
      have ha := do_assign_loc_complete ge hassign htrace
      simp [step_expr, is_loc, is_val, hcast, ha,
        check_or_stuck, option_or_stuck]
  | red_assignop op b ofs ty₁ bf v₂ ty₂ tyres m t v₁ hderef =>
      refine ⟨"red_assignop", ?_⟩
      have hd := do_deref_loc_complete ge hderef htrace
      simp [step_expr, is_loc, is_val, hd,
        check_or_stuck, option_or_stuck]
  | red_postincr idc b ofs ty bf m t v₁ op hderef hop =>
      refine ⟨"red_postincr", ?_⟩
      have hd := do_deref_loc_complete ge hderef htrace
      subst op
      simp [step_expr, is_loc, hd, check_or_stuck, option_or_stuck]
      rfl
  | red_comma v ty₁ r₂ ty m htype =>
      cases htrace
      exact ⟨"red_comma", by
        simp [step_expr, is_val, htype, check_or_stuck]⟩
  | red_paren v₁ ty₁ ty₂ ty m v hcast =>
      cases htrace
      exact ⟨"red_paren", by
        simp [step_expr, is_val, hcast, option_or_stuck]⟩
  | red_builtin ef tyargs el ty m vargs t vres m' hargs hcall =>
      obtain ⟨vtl, hvals, hcast⟩ := sem_cast_arguments_complete hargs
      have hext := do_ef_external_complete ge do_external_function
        do_inline_assembly do_external_function_complete
        do_inline_assembly_complete hcall htrace
      exact ⟨"red_builtin", by
        simp [step_expr, hvals, hcast, hext, option_or_stuck]⟩

omit [ExternalCalls] in
theorem callred_topred {a : expr} {fd : fundef} {args : List Val}
    {ty : Ctypes.type} {m : Mem} (hred : callred ge a m fd args ty) :
    ∃ rule, step_expr ge do_external_function do_inline_assembly e w
      .RV a m = topred (.Callred rule fd args ty m) := by
  cases hred with
  | red_call vf tyf m tyargs tyres cconv el ty fd vargs
      hfind hargs htype hclass =>
      obtain ⟨vtl, hvals, hcast⟩ := sem_cast_arguments_complete hargs
      exact ⟨"red_call", by
        simp [step_expr, is_val, hvals, hclass, hfind, hcast,
          option_or_stuck, htype, check_or_stuck]⟩

def reducts_incl {A B : Type} (C : A → B)
    (res₁ : reducts A) (res₂ : reducts B) : Prop :=
  ∀ C₁ rd, (C₁, rd) ∈ res₁ →
    ((fun x => C (C₁ x)), rd) ∈ res₂

omit [ExternalCalls] in
theorem reducts_incl_trans {A₁ A₂ A₃ : Type}
    {C : A₁ → A₂} {res₁ : reducts A₁} {res₂ : reducts A₂}
    (h₁ : reducts_incl C res₁ res₂)
    {C' : A₂ → A₃} {res₃ : reducts A₃}
    (h₂ : reducts_incl C' res₂ res₃) :
    reducts_incl (fun x => C' (C x)) res₁ res₃ := by
  intro C₁ rd hin
  exact h₂ _ rd (h₁ C₁ rd hin)

omit [ExternalCalls] in
theorem reducts_incl_nil {A B : Type} (C : A → B)
    (res : reducts B) : reducts_incl C [] res := by
  intro C₁ rd hin
  simp at hin

omit [ExternalCalls] in
theorem reducts_incl_val {A : Type} {a : expr} {m : Mem}
    {v : Val} {ty : Ctypes.type} (C : expr → A) (res : reducts A)
    (h : is_val a = some (v, ty)) :
    reducts_incl C
      (step_expr ge do_external_function do_inline_assembly e w .RV a m) res := by
  rw [is_val_inv h]
  exact reducts_incl_nil C res

omit [ExternalCalls] in
theorem reducts_incl_loc {A : Type} {a : expr} {m : Mem}
    {b : Block} {ofs : Ptrofs} {bf : bitfield} {ty : Ctypes.type}
    (C : expr → A) (res : reducts A)
    (h : is_loc a = some (b, ofs, bf, ty)) :
    reducts_incl C
      (step_expr ge do_external_function do_inline_assembly e w .LV a m) res := by
  rw [is_loc_inv h]
  exact reducts_incl_nil C res

omit [ExternalCalls] in
theorem reducts_incl_listval {A : Type} {a : exprlist} {m : Mem}
    {vtl : List (Val × Ctypes.type)} (C : exprlist → A)
    (res : reducts A) (h : is_val_list a = some vtl) :
    reducts_incl C
      (step_exprlist ge do_external_function do_inline_assembly e w a m) res := by
  rw [step_exprlist_val_list ge do_external_function do_inline_assembly e w
    m a (by rw [h]; simp)]
  exact reducts_incl_nil C res

omit [ExternalCalls] in
theorem reducts_incl_incontext {A B : Type} (C : A → B)
    (res : reducts A) : reducts_incl C res (incontext C res) := by
  intro C₁ rd hin
  apply List.mem_map.mpr
  exact ⟨(C₁, rd), hin, rfl⟩

omit [ExternalCalls] in
theorem reducts_incl_incontext2_left {A₁ A₂ B : Type}
    (C₁ : A₁ → B) (res₁ : reducts A₁)
    (C₂ : A₂ → B) (res₂ : reducts A₂) :
    reducts_incl C₁ res₁ (incontext2 C₁ res₁ C₂ res₂) := by
  intro C rd hin
  simp only [incontext2, List.mem_append]
  exact Or.inl (reducts_incl_incontext C₁ res₁ C rd hin)

omit [ExternalCalls] in
theorem reducts_incl_incontext2_right {A₁ A₂ B : Type}
    (C₁ : A₁ → B) (res₁ : reducts A₁)
    (C₂ : A₂ → B) (res₂ : reducts A₂) :
    reducts_incl C₂ res₂ (incontext2 C₁ res₁ C₂ res₂) := by
  intro C rd hin
  simp only [incontext2, List.mem_append]
  exact Or.inr (reducts_incl_incontext C₂ res₂ C rd hin)

omit [ExternalCalls] in
theorem step_expr_context {kfrom to : kind} {C : expr → expr}
    (hctx : context kfrom to C) : ∀ a m,
    reducts_incl C
      (step_expr ge do_external_function do_inline_assembly e w kfrom a m)
      (step_expr ge do_external_function do_inline_assembly e w to (C a) m) := by
  exact @context.rec kfrom
    (motive_1 := fun to C _ => ∀ a m,
      reducts_incl C
        (step_expr ge do_external_function do_inline_assembly e w kfrom a m)
        (step_expr ge do_external_function do_inline_assembly e w to (C a) m))
    (motive_2 := fun C _ => ∀ a m,
      reducts_incl C
        (step_expr ge do_external_function do_inline_assembly e w kfrom a m)
        (step_exprlist ge do_external_function do_inline_assembly e w (C a) m))
    (fun a m => by exact fun C₁ rd hin => hin)
    (fun C ty _ ih a m => by
      apply reducts_incl_trans (C' := fun x => expr.Ederef x ty) (ih a m)
      cases hv : is_val (C a) with
      | some vt =>
          rcases vt with ⟨v, ty'⟩
          exact reducts_incl_val ge do_external_function do_inline_assembly
            e w (fun x => expr.Ederef x ty) _ hv
      | none =>
          simpa [step_expr, hv] using
            (reducts_incl_incontext (fun x => expr.Ederef x ty)
              (step_expr ge do_external_function do_inline_assembly e w
                .RV (C a) m)))
    (fun C f ty _ ih a m => by
      apply reducts_incl_trans (C' := fun x => expr.Efield x f ty) (ih a m)
      cases hv : is_val (C a) with
      | some vt =>
          rcases vt with ⟨v, ty'⟩
          exact reducts_incl_val ge do_external_function do_inline_assembly
            e w (fun x => expr.Efield x f ty) _ hv
      | none =>
          simpa [step_expr, hv] using
            (reducts_incl_incontext (fun x => expr.Efield x f ty)
              (step_expr ge do_external_function do_inline_assembly e w
                .RV (C a) m)))
    (fun C ty _ ih a m => by
      apply reducts_incl_trans (C' := fun x => expr.Evalof x ty) (ih a m)
      cases hl : is_loc (C a) with
      | some p =>
          rcases p with ⟨b, ofs, bf, ty'⟩
          exact reducts_incl_loc ge do_external_function do_inline_assembly
            e w (fun x => expr.Evalof x ty) _ hl
      | none =>
          simpa [step_expr, hl] using
            (reducts_incl_incontext (fun x => expr.Evalof x ty)
              (step_expr ge do_external_function do_inline_assembly e w
                .LV (C a) m)))
    (fun C ty _ ih a m => by
      apply reducts_incl_trans (C' := fun x => expr.Eaddrof x ty) (ih a m)
      cases hl : is_loc (C a) with
      | some p =>
          rcases p with ⟨b, ofs, bf, ty'⟩
          exact reducts_incl_loc ge do_external_function do_inline_assembly
            e w (fun x => expr.Eaddrof x ty) _ hl
      | none =>
          simpa [step_expr, hl] using
            (reducts_incl_incontext (fun x => expr.Eaddrof x ty)
              (step_expr ge do_external_function do_inline_assembly e w
                .LV (C a) m)))
    (fun C op ty _ ih a m => by
      apply reducts_incl_trans (C' := fun x => expr.Eunop op x ty) (ih a m)
      cases hv : is_val (C a) with
      | some vt =>
          rcases vt with ⟨v, ty'⟩
          exact reducts_incl_val ge do_external_function do_inline_assembly
            e w (fun x => expr.Eunop op x ty) _ hv
      | none =>
          simpa [step_expr, hv] using
            (reducts_incl_incontext (fun x => expr.Eunop op x ty)
              (step_expr ge do_external_function do_inline_assembly e w
                .RV (C a) m)))
    (fun C op e₂ ty _ ih a m => by
      apply reducts_incl_trans
        (C' := fun x => expr.Ebinop op x e₂ ty) (ih a m)
      cases hv : is_val (C a) with
      | some vt =>
          rcases vt with ⟨v, ty'⟩
          exact reducts_incl_val ge do_external_function do_inline_assembly
            e w (fun x => expr.Ebinop op x e₂ ty) _ hv
      | none =>
          simpa [step_expr, hv] using
            (reducts_incl_incontext2_left
              (fun x => expr.Ebinop op x e₂ ty)
              (step_expr ge do_external_function do_inline_assembly e w
                .RV (C a) m)
              (fun x => expr.Ebinop op (C a) x ty)
              (step_expr ge do_external_function do_inline_assembly e w
                .RV e₂ m)))
    (fun C op e₁ ty _ ih a m => by
      apply reducts_incl_trans
        (C' := fun x => expr.Ebinop op e₁ x ty) (ih a m)
      cases hv : is_val (C a) with
      | some vt =>
          rcases vt with ⟨v, ty'⟩
          exact reducts_incl_val ge do_external_function do_inline_assembly
            e w (fun x => expr.Ebinop op e₁ x ty) _ hv
      | none =>
          cases hv₁ : is_val e₁ <;>
            simpa [step_expr, hv, hv₁] using
              (reducts_incl_incontext2_right
                (fun x => expr.Ebinop op x (C a) ty)
                (step_expr ge do_external_function do_inline_assembly e w
                  .RV e₁ m)
                (fun x => expr.Ebinop op e₁ x ty)
                (step_expr ge do_external_function do_inline_assembly e w
                  .RV (C a) m)))
    (fun C ty _ ih a m => by
      apply reducts_incl_trans (C' := fun x => expr.Ecast x ty) (ih a m)
      cases hv : is_val (C a) with
      | some vt =>
          rcases vt with ⟨v, ty'⟩
          exact reducts_incl_val ge do_external_function do_inline_assembly
            e w (fun x => expr.Ecast x ty) _ hv
      | none =>
          simpa [step_expr, hv] using
            (reducts_incl_incontext (fun x => expr.Ecast x ty)
              (step_expr ge do_external_function do_inline_assembly e w
                .RV (C a) m)))
    (fun C r₂ ty _ ih a m => by
      apply reducts_incl_trans
        (C' := fun x => expr.Eseqand x r₂ ty) (ih a m)
      cases hv : is_val (C a) with
      | some vt =>
          rcases vt with ⟨v, ty'⟩
          exact reducts_incl_val ge do_external_function do_inline_assembly
            e w (fun x => expr.Eseqand x r₂ ty) _ hv
      | none =>
          simpa [step_expr, hv] using
            (reducts_incl_incontext (fun x => expr.Eseqand x r₂ ty)
              (step_expr ge do_external_function do_inline_assembly e w
                .RV (C a) m)))
    (fun C r₂ ty _ ih a m => by
      apply reducts_incl_trans
        (C' := fun x => expr.Eseqor x r₂ ty) (ih a m)
      cases hv : is_val (C a) with
      | some vt =>
          rcases vt with ⟨v, ty'⟩
          exact reducts_incl_val ge do_external_function do_inline_assembly
            e w (fun x => expr.Eseqor x r₂ ty) _ hv
      | none =>
          simpa [step_expr, hv] using
            (reducts_incl_incontext (fun x => expr.Eseqor x r₂ ty)
              (step_expr ge do_external_function do_inline_assembly e w
                .RV (C a) m)))
    (fun C r₂ r₃ ty _ ih a m => by
      apply reducts_incl_trans
        (C' := fun x => expr.Econdition x r₂ r₃ ty) (ih a m)
      cases hv : is_val (C a) with
      | some vt =>
          rcases vt with ⟨v, ty'⟩
          exact reducts_incl_val ge do_external_function do_inline_assembly
            e w (fun x => expr.Econdition x r₂ r₃ ty) _ hv
      | none =>
          simpa [step_expr, hv] using
            (reducts_incl_incontext
              (fun x => expr.Econdition x r₂ r₃ ty)
              (step_expr ge do_external_function do_inline_assembly e w
                .RV (C a) m)))
    (fun C e₂ ty _ ih a m => by
      apply reducts_incl_trans
        (C' := fun x => expr.Eassign x e₂ ty) (ih a m)
      cases hl : is_loc (C a) with
      | some p =>
          rcases p with ⟨b, ofs, bf, ty'⟩
          exact reducts_incl_loc ge do_external_function do_inline_assembly
            e w (fun x => expr.Eassign x e₂ ty) _ hl
      | none =>
          simpa [step_expr, hl] using
            (reducts_incl_incontext2_left
              (fun x => expr.Eassign x e₂ ty)
              (step_expr ge do_external_function do_inline_assembly e w
                .LV (C a) m)
              (fun x => expr.Eassign (C a) x ty)
              (step_expr ge do_external_function do_inline_assembly e w
                .RV e₂ m)))
    (fun C e₁ ty _ ih a m => by
      apply reducts_incl_trans
        (C' := fun x => expr.Eassign e₁ x ty) (ih a m)
      cases hv : is_val (C a) with
      | some vt =>
          rcases vt with ⟨v, ty'⟩
          exact reducts_incl_val ge do_external_function do_inline_assembly
            e w (fun x => expr.Eassign e₁ x ty) _ hv
      | none =>
          cases hl₁ : is_loc e₁ <;>
            simpa [step_expr, hv, hl₁] using
              (reducts_incl_incontext2_right
                (fun x => expr.Eassign x (C a) ty)
                (step_expr ge do_external_function do_inline_assembly e w
                  .LV e₁ m)
                (fun x => expr.Eassign e₁ x ty)
                (step_expr ge do_external_function do_inline_assembly e w
                  .RV (C a) m)))
    (fun C op e₂ tyres ty _ ih a m => by
      apply reducts_incl_trans
        (C' := fun x => expr.Eassignop op x e₂ tyres ty) (ih a m)
      cases hl : is_loc (C a) with
      | some p =>
          rcases p with ⟨b, ofs, bf, ty'⟩
          exact reducts_incl_loc ge do_external_function do_inline_assembly
            e w (fun x => expr.Eassignop op x e₂ tyres ty) _ hl
      | none =>
          simpa [step_expr, hl] using
            (reducts_incl_incontext2_left
              (fun x => expr.Eassignop op x e₂ tyres ty)
              (step_expr ge do_external_function do_inline_assembly e w
                .LV (C a) m)
              (fun x => expr.Eassignop op (C a) x tyres ty)
              (step_expr ge do_external_function do_inline_assembly e w
                .RV e₂ m)))
    (fun C op e₁ tyres ty _ ih a m => by
      apply reducts_incl_trans
        (C' := fun x => expr.Eassignop op e₁ x tyres ty) (ih a m)
      cases hv : is_val (C a) with
      | some vt =>
          rcases vt with ⟨v, ty'⟩
          exact reducts_incl_val ge do_external_function do_inline_assembly
            e w (fun x => expr.Eassignop op e₁ x tyres ty) _ hv
      | none =>
          cases hl₁ : is_loc e₁ <;>
            simpa [step_expr, hv, hl₁] using
              (reducts_incl_incontext2_right
                (fun x => expr.Eassignop op x (C a) tyres ty)
                (step_expr ge do_external_function do_inline_assembly e w
                  .LV e₁ m)
                (fun x => expr.Eassignop op e₁ x tyres ty)
                (step_expr ge do_external_function do_inline_assembly e w
                  .RV (C a) m)))
    (fun C idc ty _ ih a m => by
      apply reducts_incl_trans
        (C' := fun x => expr.Epostincr idc x ty) (ih a m)
      cases hl : is_loc (C a) with
      | some p =>
          rcases p with ⟨b, ofs, bf, ty'⟩
          exact reducts_incl_loc ge do_external_function do_inline_assembly
            e w (fun x => expr.Epostincr idc x ty) _ hl
      | none =>
          simpa [step_expr, hl] using
            (reducts_incl_incontext (fun x => expr.Epostincr idc x ty)
              (step_expr ge do_external_function do_inline_assembly e w
                .LV (C a) m)))
    (fun C el ty _ ih a m => by
      apply reducts_incl_trans
        (C' := fun x => expr.Ecall x el ty) (ih a m)
      cases hv : is_val (C a) with
      | some vt =>
          rcases vt with ⟨v, ty'⟩
          exact reducts_incl_val ge do_external_function do_inline_assembly
            e w (fun x => expr.Ecall x el ty) _ hv
      | none =>
          simpa [step_expr, hv] using
            (reducts_incl_incontext2_left
              (fun x => expr.Ecall x el ty)
              (step_expr ge do_external_function do_inline_assembly e w
                .RV (C a) m)
              (fun x => expr.Ecall (C a) x ty)
              (step_exprlist ge do_external_function do_inline_assembly e w
                el m)))
    (fun C e₁ ty _ ih a m => by
      apply reducts_incl_trans
        (C' := fun x => expr.Ecall e₁ x ty) (ih a m)
      cases hvl : is_val_list (C a) with
      | some vtl =>
          exact reducts_incl_listval ge do_external_function
            do_inline_assembly e w (fun x => expr.Ecall e₁ x ty) _ hvl
      | none =>
          cases hv₁ : is_val e₁ <;>
            simpa [step_expr, hvl, hv₁] using
              (reducts_incl_incontext2_right
                (fun x => expr.Ecall x (C a) ty)
                (step_expr ge do_external_function do_inline_assembly e w
                  .RV e₁ m)
                (fun x => expr.Ecall e₁ x ty)
                (step_exprlist ge do_external_function do_inline_assembly e w
                  (C a) m)))
    (fun C ef tyargs ty _ ih a m => by
      apply reducts_incl_trans
        (C' := fun x => expr.Ebuiltin ef tyargs x ty) (ih a m)
      cases hvl : is_val_list (C a) with
      | some vtl =>
          exact reducts_incl_listval ge do_external_function
            do_inline_assembly e w
              (fun x => expr.Ebuiltin ef tyargs x ty) _ hvl
      | none =>
          simpa [step_expr, hvl] using
            (reducts_incl_incontext
              (fun x => expr.Ebuiltin ef tyargs x ty)
              (step_exprlist ge do_external_function do_inline_assembly e w
                (C a) m)))
    (fun C e₂ ty _ ih a m => by
      apply reducts_incl_trans
        (C' := fun x => expr.Ecomma x e₂ ty) (ih a m)
      cases hv : is_val (C a) with
      | some vt =>
          rcases vt with ⟨v, ty'⟩
          exact reducts_incl_val ge do_external_function do_inline_assembly
            e w (fun x => expr.Ecomma x e₂ ty) _ hv
      | none =>
          simpa [step_expr, hv] using
            (reducts_incl_incontext (fun x => expr.Ecomma x e₂ ty)
              (step_expr ge do_external_function do_inline_assembly e w
                .RV (C a) m)))
    (fun C tycast ty _ ih a m => by
      apply reducts_incl_trans
        (C' := fun x => expr.Eparen x tycast ty) (ih a m)
      cases hv : is_val (C a) with
      | some vt =>
          rcases vt with ⟨v, ty'⟩
          exact reducts_incl_val ge do_external_function do_inline_assembly
            e w (fun x => expr.Eparen x tycast ty) _ hv
      | none =>
          simpa [step_expr, hv] using
            (reducts_incl_incontext (fun x => expr.Eparen x tycast ty)
              (step_expr ge do_external_function do_inline_assembly e w
                .RV (C a) m)))
    (fun C el _ ih a m => by
      apply reducts_incl_trans
        (C' := fun x => exprlist.Econs x el) (ih a m)
      exact reducts_incl_incontext2_left
        (fun x => exprlist.Econs x el)
        (step_expr ge do_external_function do_inline_assembly e w .RV (C a) m)
        (fun x => exprlist.Econs (C a) x)
        (step_exprlist ge do_external_function do_inline_assembly e w el m))
    (fun C e₁ _ ih a m => by
      apply reducts_incl_trans
        (C' := fun x => exprlist.Econs e₁ x) (ih a m)
      exact reducts_incl_incontext2_right
        (fun x => exprlist.Econs x (C a))
        (step_expr ge do_external_function do_inline_assembly e w .RV e₁ m)
        (fun x => exprlist.Econs e₁ x)
        (step_exprlist ge do_external_function do_inline_assembly e w (C a) m))
    to C hctx

omit [ExternalCalls] in
theorem step_exprlist_context {kfrom : kind} {C : expr → exprlist}
    (hctx : contextlist kfrom C) : ∀ a m,
    reducts_incl C
      (step_expr ge do_external_function do_inline_assembly e w kfrom a m)
      (step_exprlist ge do_external_function do_inline_assembly e w (C a) m) := by
  -- Embed a list context into a call context and use the expression theorem.
  let callC : expr → expr := fun x =>
    .Ecall (.Eval .Vundef .Tvoid) (C x) .Tvoid
  have hc : context kfrom .RV callC :=
    .ctx_call_right kfrom C (.Eval .Vundef .Tvoid) .Tvoid hctx
  have hi := step_expr_context ge do_external_function do_inline_assembly
    e w hc
  intro a m C₁ rd hin
  have hout := hi a m C₁ rd hin
  cases hvl : is_val_list (C a) with
  | none =>
      have hx : ∃ C₂,
          (C₂, rd) ∈ step_exprlist ge do_external_function
            do_inline_assembly e w (C a) m ∧
          (fun x => expr.Ecall (.Eval .Vundef .Tvoid) (C₂ x) .Tvoid) =
            (fun x => expr.Ecall (.Eval .Vundef .Tvoid) (C (C₁ x)) .Tvoid) := by
        simpa [callC, step_expr, is_val, hvl, incontext2, incontext] using hout
      obtain ⟨C₂, hmem, heq⟩ := hx
      have hfun : C₂ = fun x => C (C₁ x) := by
        funext x
        have hx := congrFun heq x
        injection hx
      rw [hfun] at hmem
      exact hmem
  | some vtl =>
      simp [callC, step_expr, is_val, hvl, classify_fun, stuck] at hout
      have hx := congrFun hout.1 (.Eval .Vundef .Tvoid)
      simp [id] at hx

private def possible_event_exec (w : World) : Event → Option World
  | .Event_syscall name args res =>
      match nextworld_io w name args with
      | some (res', w') => if res' = res then some w' else none
      | none => none
  | .Event_vload chunk id ofs res =>
      match nextworld_vload w chunk id ofs with
      | some (res', w') => if res' = res then some w' else none
      | none => none
  | .Event_vstore chunk id ofs value =>
      nextworld_vstore w chunk id ofs value
  | .Event_annot _ _ => some w

omit [ExternalCalls] in
private theorem possible_event_exec_sound {w w' : World} {ev : Event}
    (h : possible_event_exec w ev = some w') : PossibleEvent w ev w' := by
  cases ev with
  | Event_syscall name args res =>
      cases hn : nextworld_io w name args with
      | none => simp [possible_event_exec, hn] at h
      | some p =>
          rcases p with ⟨res', w₁⟩
          by_cases heq : res' = res
          · subst res'
            simp [possible_event_exec, hn] at h
            subst w₁
            exact .possible_event_syscall w name args res w' hn
          · simp [possible_event_exec, hn, heq] at h
  | Event_vload chunk id ofs res =>
      cases hn : nextworld_vload w chunk id ofs with
      | none => simp [possible_event_exec, hn] at h
      | some p =>
          rcases p with ⟨res', w₁⟩
          by_cases heq : res' = res
          · subst res'
            simp [possible_event_exec, hn] at h
            subst w₁
            exact .possible_event_vload w chunk id ofs res w' hn
          · simp [possible_event_exec, hn, heq] at h
  | Event_vstore chunk id ofs value =>
      exact .possible_event_vstore w chunk id ofs value w' h
  | Event_annot text args =>
      simp [possible_event_exec] at h
      subst w'
      exact .possible_event_annot w text args

omit [ExternalCalls] in
private theorem possible_event_exec_complete {w w' : World} {ev : Event}
    (h : PossibleEvent w ev w') : possible_event_exec w ev = some w' := by
  cases h with
  | possible_event_syscall name args res w' hn =>
      simp [possible_event_exec, hn]
  | possible_event_vload chunk id ofs res w' hn =>
      simp [possible_event_exec, hn]
  | possible_event_vstore chunk id ofs value w' hn =>
      exact hn
  | possible_event_annot text args =>
      rfl

private def possible_trace_exec : World → Trace → Option World
  | w, [] => some w
  | w, ev :: t => do
      let w' ← possible_event_exec w ev
      possible_trace_exec w' t

omit [ExternalCalls] in
private theorem possible_trace_exec_sound {w w' : World} {t : Trace}
    (h : possible_trace_exec w t = some w') : PossibleTrace w t w' := by
  induction t generalizing w with
  | nil =>
      simp [possible_trace_exec] at h
      subst w'
      exact .possible_trace_nil w
  | cons ev t ih =>
      cases he : possible_event_exec w ev with
      | none => simp [possible_trace_exec, he] at h
      | some w₁ =>
          have htail : possible_trace_exec w₁ t = some w' := by
            simpa [possible_trace_exec, he] using h
          exact .possible_trace_cons (possible_event_exec_sound he)
            (ih htail)

omit [ExternalCalls] in
private theorem possible_trace_exec_complete {w w' : World} {t : Trace}
    (h : PossibleTrace w t w') : possible_trace_exec w t = some w' := by
  induction h with
  | possible_trace_nil => rfl
  | possible_trace_cons hev _ ih =>
      simp [possible_trace_exec, possible_event_exec_complete hev, ih]

omit [ExternalCalls] in
private theorem possible_trace_split (w : World) (t : Trace) :
    (∃ w', PossibleTrace w t w') ∨ (∀ w', ¬ PossibleTrace w t w') := by
  cases h : possible_trace_exec w t with
  | some w' => exact Or.inl ⟨w', possible_trace_exec_sound h⟩
  | none =>
      right
      intro w' htrace
      rw [possible_trace_exec_complete htrace] at h
      contradiction

include do_external_function_sound do_external_function_complete
  do_inline_assembly_sound do_inline_assembly_complete in
theorem not_stuckred_imm_safe {m : Mem} {a : expr} {k : kind}
    (hnostuck : ∀ C, ¬ (C, reduction.Stuckred) ∈
      step_expr ge do_external_function do_inline_assembly e w k a m) :
    imm_safe_t ge e w k a m := by
  have hs := step_expr_sound ge do_external_function do_inline_assembly
    do_external_function_sound do_external_function_complete
    do_inline_assembly_sound do_inline_assembly_complete e w a k m
  cases hres : step_expr ge do_external_function do_inline_assembly e w k a m with
  | nil =>
      have hnormal := hs.2 hres
      cases k with
      | LV =>
          cases hl : is_loc a with
          | none => exact False.elim (hnormal hl)
          | some p =>
              rcases p with ⟨b, ofs, bf, ty⟩
              rw [is_loc_inv hl]
              exact .imm_safe_t_loc b ofs ty bf m
      | RV =>
          cases hv : is_val a with
          | none => exact False.elim (hnormal hv)
          | some p =>
              rcases p with ⟨v, ty⟩
              rw [is_val_inv hv]
              exact .imm_safe_t_val v ty m
  | cons z zs =>
      rcases z with ⟨C, rd⟩
      have hin : (C, rd) ∈
          step_expr ge do_external_function do_inline_assembly e w k a m := by
        rw [hres]
        simp
      obtain ⟨a', k', hctx, ha, hok⟩ := hs.1 C rd hin
      cases rd with
      | Stuckred => exact False.elim (hnostuck C hin)
      | Lred rule l' m' =>
          cases k' with
          | LV =>
              subst a
              exact .imm_safe_t_lred k C a' m l' m' hok hctx
          | RV => simp [reduction_ok] at hok
      | Rred rule r' m' t =>
          cases k' with
          | LV => simp [reduction_ok] at hok
          | RV =>
              rcases hok with ⟨hred, w', htrace⟩
              subst a
              exact .imm_safe_t_rred k C a' m t r' m' w'
                hred htrace hctx
      | Callred rule fd args ty m' =>
          cases k' with
          | LV => simp [reduction_ok] at hok
          | RV =>
              rcases hok with ⟨hred, rfl⟩
              subst a
              exact .imm_safe_t_callred k C a' m' fd args ty hred hctx

include do_external_function_sound do_external_function_complete
  do_inline_assembly_sound do_inline_assembly_complete in
theorem not_imm_safe_stuck_red {m : Mem} {a : expr} {k : kind}
    {C : expr → expr} (hctx : context k .RV C)
    (hunsafe : ¬ imm_safe_t ge e w k a m) :
    ∃ C', (C', reduction.Stuckred) ∈
      step_expr ge do_external_function do_inline_assembly e w .RV (C a) m := by
  have hs := step_expr_sound ge do_external_function do_inline_assembly
    do_external_function_sound do_external_function_complete
    do_inline_assembly_sound do_inline_assembly_complete e w a k m
  have hinner : ∃ C', (C', reduction.Stuckred) ∈
      step_expr ge do_external_function do_inline_assembly e w k a m := by
    cases hres : step_expr ge do_external_function do_inline_assembly e w k a m with
    | nil =>
        exfalso
        apply hunsafe
        apply not_stuckred_imm_safe ge do_external_function
          do_inline_assembly do_external_function_sound
          do_external_function_complete do_inline_assembly_sound
          do_inline_assembly_complete e w
        intro C' hin
        rw [hres] at hin
        simp at hin
    | cons z zs =>
        rcases z with ⟨C', rd⟩
        have hin : (C', rd) ∈
            step_expr ge do_external_function do_inline_assembly e w k a m := by
          rw [hres]
          simp
        obtain ⟨a', k', hc, ha, hok⟩ := hs.1 C' rd hin
        cases rd with
        | Stuckred =>
            refine ⟨C', ?_⟩
            simp
        | Lred rule l' m' =>
            exfalso
            apply hunsafe
            cases k' with
            | LV =>
                subst a
                exact .imm_safe_t_lred k C' a' m l' m' hok hc
            | RV => simp [reduction_ok] at hok
        | Rred rule r' m' t =>
            exfalso
            apply hunsafe
            cases k' with
            | LV => simp [reduction_ok] at hok
            | RV =>
                rcases hok with ⟨hred, w', ht⟩
                subst a
                exact .imm_safe_t_rred k C' a' m t r' m' w' hred ht hc
        | Callred rule fd args ty m' =>
            exfalso
            apply hunsafe
            cases k' with
            | LV => simp [reduction_ok] at hok
            | RV =>
                rcases hok with ⟨hred, rfl⟩
                subst a
                exact .imm_safe_t_callred k C' a' m' fd args ty hred hc
  obtain ⟨C', hin⟩ := hinner
  refine ⟨fun x => C (C' x), ?_⟩
  exact step_expr_context ge do_external_function do_inline_assembly
    e w hctx a m C' .Stuckred hin

theorem imm_safe_imm_safe_t {k : kind} {a : expr} {m : Mem}
    (h : imm_safe ge e k a m) :
    imm_safe_t ge e w k a m ∨
      ∃ C a₁ t a₁' m', context .RV k C ∧ a = C a₁ ∧
        rred ge a₁ m t a₁' m' ∧
        ∀ w', ¬ PossibleTrace w t w' := by
  cases h with
  | imm_safe_val v ty m => exact Or.inl (.imm_safe_t_val v ty m)
  | imm_safe_loc b ofs bf ty m =>
      exact Or.inl (.imm_safe_t_loc b ofs ty bf m)
  | imm_safe_lred to C a m a' m' hred hctx =>
      exact Or.inl (.imm_safe_t_lred k C a m a' m' hred hctx)
  | imm_safe_rred to C a m t a' m' hred hctx =>
      cases possible_trace_split w t with
      | inl hpossible =>
          obtain ⟨w', htrace⟩ := hpossible
          exact Or.inl (.imm_safe_t_rred k C a m t a' m' w'
            hred htrace hctx)
      | inr himpossible =>
          exact Or.inr ⟨C, a, t, a', m', hctx, rfl, hred, himpossible⟩
  | imm_safe_callred to C a m fd args ty hred hctx =>
      exact Or.inl (.imm_safe_t_callred k C a m fd args ty hred hctx)

def can_crash_world (w : World) (S : state) : Prop :=
  ∃ t S', Csem.step ge S t S' ∧ ∀ w', ¬ PossibleTrace w t w'

theorem not_imm_safe_t {K : kind} {C : expr → expr} {a : expr}
    {m : Mem} {f : function} {k : cont}
    [Decidable (imm_safe ge e K a m)]
    (hctx : context K .RV C)
    (hunsafe : ¬ imm_safe_t ge e w K a m) :
    Csem.step ge (.ExprState f (C a) k e m) E0 .Stuckstate ∨
      can_crash_world ge w (.ExprState f (C a) k e m) := by
  by_cases hs : imm_safe ge e K a m
  · cases imm_safe_imm_safe_t ge e w hs with
    | inl ht => exact False.elim (hunsafe ht)
    | inr hcrash =>
        obtain ⟨C₁, a₁, t, a₁', m', hc₁, ha, hred, htrace⟩ := hcrash
        right
        refine ⟨t, .ExprState f (C (C₁ a₁')) k e m', ?_, htrace⟩
        subst a
        left
        exact .step_rred (fun x => C (C₁ x)) f a₁ k e m t a₁' m'
          hred (context_compose hctx hc₁)
  · left
    left
    exact .step_stuck C f a k e m K hctx hs

end EXPRS

/-! ## Transitions over states -/

section STATE_EXEC

variable (ge : Csem.genv)
variable [ExternalCalls]
variable (do_external_function do_inline_assembly : ExternalRunner)
variable (do_external_function_sound : ∀ id sg se vargs m t vres m' w w',
  do_external_function id sg se w vargs m = some (w', t, vres, m') →
  ExternalCalls.external_functions_sem id sg se vargs m t vres m' ∧
    PossibleTrace w t w')
variable (do_external_function_complete : ∀ id sg se vargs m t vres m' w w',
  ExternalCalls.external_functions_sem id sg se vargs m t vres m' →
  PossibleTrace w t w' →
  do_external_function id sg se w vargs m = some (w', t, vres, m'))
variable (do_inline_assembly_sound : ∀ text sg se vargs m t vres m' w w',
  do_inline_assembly text sg se w vargs m = some (w', t, vres, m') →
  ExternalCalls.inline_assembly_sem text sg se vargs m t vres m' ∧
    PossibleTrace w t w')
variable (do_inline_assembly_complete : ∀ text sg se vargs m t vres m' w w',
  ExternalCalls.inline_assembly_sem text sg se vargs m t vres m' →
  PossibleTrace w t w' →
  do_inline_assembly text sg se w vargs m = some (w', t, vres, m'))

def do_alloc_variables : Csem.env → Mem →
    List (Ident × Ctypes.type) → Csem.env × Mem
  | e, m, [] => (e, m)
  | e, m, (id, ty) :: vars =>
      let (m₁, b₁) := Mem.alloc m 0 (sizeof ge.genv_cenv ty)
      do_alloc_variables (PTree.set id (b₁, ty) e) m₁ vars

omit [ExternalCalls] in
theorem do_alloc_variables_sound (l : List (Ident × Ctypes.type))
    (e : Csem.env) (m : Mem) :
    alloc_variables ge e m l (do_alloc_variables ge e m l).1
      (do_alloc_variables ge e m l).2 := by
  induction l generalizing e m with
  | nil => exact .alloc_variables_nil e m
  | cons p l ih =>
      rcases p with ⟨id, ty⟩
      cases ha : Mem.alloc m 0 (sizeof ge.genv_cenv ty) with
      | mk m₁ b₁ =>
          simp [do_alloc_variables, ha]
          exact .alloc_variables_cons e m id ty l m₁ b₁
            (do_alloc_variables ge (PTree.set id (b₁, ty) e) m₁ l).2
            (do_alloc_variables ge (PTree.set id (b₁, ty) e) m₁ l).1
            ha (ih (PTree.set id (b₁, ty) e) m₁)

omit [ExternalCalls] in
theorem do_alloc_variables_complete {e₁ : Csem.env} {m₁ : Mem}
    {l : List (Ident × Ctypes.type)} {e₂ : Csem.env} {m₂ : Mem}
    (h : alloc_variables ge e₁ m₁ l e₂ m₂) :
    do_alloc_variables ge e₁ m₁ l = (e₂, m₂) := by
  induction h with
  | alloc_variables_nil => rfl
  | alloc_variables_cons e m id ty vars m₁ b₁ m₂ e₂ halloc _ ih =>
      simp [do_alloc_variables, halloc, ih]

def sem_bind_parameters (w : World) (e : Csem.env) :
    Mem → List (Ident × Ctypes.type) → List Val → Option Mem
  | m, [], [] => some m
  | m, (id, ty) :: params, v₁ :: vl =>
      match PTree.get id e with
      | none => none
      | some (b, ty') =>
          if ty = ty' then
            match do_assign_loc ge w ty m b POfs.zero .Full v₁ with
            | some (_, [], m₁, _) => sem_bind_parameters w e m₁ params vl
            | _ => none
          else none
  | _, _, _ => none

omit [ExternalCalls] in
theorem sem_bind_parameters_sound {w : World} {e : Csem.env} {m : Mem}
    {l : List (Ident × Ctypes.type)} {lv : List Val} {m' : Mem}
    (h : sem_bind_parameters ge w e m l lv = some m') :
    bind_parameters ge e m l lv m' := by
  induction l generalizing m lv with
  | nil =>
      cases lv with
      | nil =>
          simp [sem_bind_parameters] at h
          subst m'
          exact .bind_parameters_nil m
      | cons v vl => simp [sem_bind_parameters] at h
  | cons p params ih =>
      rcases p with ⟨id, ty⟩
      cases lv with
      | nil => simp [sem_bind_parameters] at h
      | cons v₁ vl =>
          cases hg : PTree.get id e with
          | none => simp [sem_bind_parameters, hg] at h
          | some p =>
              rcases p with ⟨b, ty'⟩
              by_cases ht : ty = ty'
              · subst ty'
                cases ha : do_assign_loc ge w ty m b POfs.zero .Full v₁ with
                | none => simp [sem_bind_parameters, hg, ha] at h
                | some result =>
                    rcases result with ⟨w', t, m₁, v'⟩
                    cases t with
                    | nil =>
                        have htail : sem_bind_parameters ge w e m₁ params vl =
                            some m' := by
                          simpa [sem_bind_parameters, hg, ha] using h
                        obtain ⟨hassign, htrace⟩ := do_assign_loc_sound ge ha
                        cases htrace
                        exact .bind_parameters_cons m id ty params v₁ vl v'
                          b m₁ m' hg hassign (ih htail)
                    | cons ev t => simp [sem_bind_parameters, hg, ha] at h
              · simp [sem_bind_parameters, hg, ht] at h

omit [ExternalCalls] in
theorem sem_bind_parameters_complete {w : World} {e : Csem.env} {m : Mem}
    {l : List (Ident × Ctypes.type)} {lv : List Val} {m' : Mem}
    (h : bind_parameters ge e m l lv m') :
    sem_bind_parameters ge w e m l lv = some m' := by
  induction h with
  | bind_parameters_nil => rfl
  | bind_parameters_cons m id ty params v₁ vl v₁' b m₁ m₂
      hget hassign _ ih =>
      have ha := do_assign_loc_complete ge hassign (.possible_trace_nil w)
      simp [sem_bind_parameters, hget, ha, E0, ih]

inductive transition : Type where
  | TR (rule : String) (t : Trace) (S' : state)

def expr_final_state (f : function) (k : cont) (e : Csem.env)
    (C_rd : (expr → expr) × reduction) : transition :=
  match C_rd.2 with
  | .Lred rule a m => .TR rule E0 (.ExprState f (C_rd.1 a) k e m)
  | .Rred rule a m t => .TR rule t (.ExprState f (C_rd.1 a) k e m)
  | .Callred rule fd vargs ty m =>
      .TR rule E0 (.Callstate fd vargs (.Kcall f e C_rd.1 ty k) m)
  | .Stuckred => .TR "step_stuck" E0 .Stuckstate

def ret (rule : String) (S : state) : List transition :=
  [.TR rule E0 S]

def do_step (w : World) : state → List transition
  | .ExprState f a k e m =>
      match is_val a with
      | some (v, ty) =>
          match k with
          | .Kdo k => ret "step_do_2" (.State f .Sskip k e m)
          | .Kifthenelse s₁ s₂ k =>
              match bool_val v ty m with
              | some b => ret "step_ifthenelse_2"
                  (.State f (if b then s₁ else s₂) k e m)
              | none => []
          | .Kwhile1 x s k =>
              match bool_val v ty m with
              | some true => ret "step_while_true" (.State f s (.Kwhile2 x s k) e m)
              | some false => ret "step_while_false" (.State f .Sskip k e m)
              | none => []
          | .Kdowhile2 x s k =>
              match bool_val v ty m with
              | some true => ret "step_dowhile_true" (.State f (.Sdowhile x s) k e m)
              | some false => ret "step_dowhile_false" (.State f .Sskip k e m)
              | none => []
          | .Kfor2 a₂ a₃ s k =>
              match bool_val v ty m with
              | some true => ret "step_for_true" (.State f s (.Kfor3 a₂ a₃ s k) e m)
              | some false => ret "step_for_false" (.State f .Sskip k e m)
              | none => []
          | .Kreturn k =>
              match sem_cast v ty f.fn_return m with
              | none => []
              | some v' =>
                  match Mem.free_list m (blocks_of_env ge e) with
                  | some m' => ret "step_return_2" (.Returnstate v' (call_cont k) m')
                  | none => []
          | .Kswitch1 sl k =>
              match sem_switch_arg v ty with
              | some n => ret "step_expr_switch"
                  (.State f (seq_of_labeled_statement (select_switch n sl))
                    (.Kswitch2 k) e m)
              | none => []
          | _ => []
      | none =>
          (step_expr ge do_external_function do_inline_assembly e w .RV a m).map
            (expr_final_state f k e)
  | .State f s k e m =>
      match s, k with
      | .Sdo x, k => ret "step_do_1" (.ExprState f x (.Kdo k) e m)
      | .Ssequence s₁ s₂, k => ret "step_seq" (.State f s₁ (.Kseq s₂ k) e m)
      | .Sskip, .Kseq s k => ret "step_skip_seq" (.State f s k e m)
      | .Scontinue, .Kseq _ k => ret "step_continue_seq" (.State f .Scontinue k e m)
      | .Sbreak, .Kseq _ k => ret "step_break_seq" (.State f .Sbreak k e m)
      | .Sifthenelse a s₁ s₂, k =>
          ret "step_ifthenelse_1" (.ExprState f a (.Kifthenelse s₁ s₂ k) e m)
      | .Swhile x body, k => ret "step_while" (.ExprState f x (.Kwhile1 x body k) e m)
      | .Sskip, .Kwhile2 x body k
      | .Scontinue, .Kwhile2 x body k =>
          ret "step_skip_or_continue_while" (.State f (.Swhile x body) k e m)
      | .Sbreak, .Kwhile2 _ _ k => ret "step_break_while" (.State f .Sskip k e m)
      | .Sdowhile x body, k => ret "step_dowhile" (.State f body (.Kdowhile1 x body k) e m)
      | .Sskip, .Kdowhile1 x body k
      | .Scontinue, .Kdowhile1 x body k =>
          ret "step_skip_or_continue_dowhile" (.ExprState f x (.Kdowhile2 x body k) e m)
      | .Sbreak, .Kdowhile1 _ _ k => ret "step_break_dowhile" (.State f .Sskip k e m)
      | .Sfor a₁ a₂ a₃ body, k =>
          match is_skip a₁ with
          | isTrue _ =>
              ret "step_for" (.ExprState f a₂ (.Kfor2 a₂ a₃ body k) e m)
          | isFalse _ =>
              ret "step_for_start"
                (.State f a₁ (.Kseq (.Sfor .Sskip a₂ a₃ body) k) e m)
      | .Sskip, .Kfor3 a₂ a₃ body k
      | .Scontinue, .Kfor3 a₂ a₃ body k =>
          ret "step_skip_or_continue_for3" (.State f a₃ (.Kfor4 a₂ a₃ body k) e m)
      | .Sbreak, .Kfor3 _ _ _ k => ret "step_break_for3" (.State f .Sskip k e m)
      | .Sskip, .Kfor4 a₂ a₃ body k =>
          ret "step_skip_for4" (.State f (.Sfor .Sskip a₂ a₃ body) k e m)
      | .Sreturn none, k =>
          match Mem.free_list m (blocks_of_env ge e) with
          | some m' => ret "step_return_0" (.Returnstate .Vundef (call_cont k) m')
          | none => []
      | .Sreturn (some x), k => ret "step_return_1" (.ExprState f x (.Kreturn k) e m)
      | .Sskip, k@(.Kstop) =>
          match Mem.free_list m (blocks_of_env ge e) with
          | some m' => ret "step_skip_call" (.Returnstate .Vundef k m')
          | none => []
      | .Sskip, k@(.Kcall ..) =>
          match Mem.free_list m (blocks_of_env ge e) with
          | some m' => ret "step_skip_call" (.Returnstate .Vundef k m')
          | none => []
      | .Sswitch x sl, k => ret "step_switch" (.ExprState f x (.Kswitch1 sl k) e m)
      | .Sskip, .Kswitch2 k
      | .Sbreak, .Kswitch2 k => ret "step_skip_break_switch" (.State f .Sskip k e m)
      | .Scontinue, .Kswitch2 k => ret "step_continue_switch" (.State f .Scontinue k e m)
      | .Slabel _ s, k => ret "step_label" (.State f s k e m)
      | .Sgoto lbl, k =>
          match find_label lbl f.fn_body (call_cont k) with
          | some (s', k') => ret "step_goto" (.State f s' k' e m)
          | none => []
      | _, _ => []
  | .Callstate fd vargs k m =>
      match fd with
      | .Internal f =>
          if List.Nodup (var_names f.fn_params ++ var_names f.fn_vars) then
            let (e, m₁) := do_alloc_variables ge empty_env m (f.fn_params ++ f.fn_vars)
            match sem_bind_parameters ge w e m₁ f.fn_params vargs with
            | some m₂ => ret "step_internal_function" (.State f f.fn_body k e m₂)
            | none => []
          else []
      | .External ef _ _ _ =>
          match do_external ge do_external_function do_inline_assembly ef w vargs m with
          | some (_, t, v, m') => [.TR "step_external_function" t (.Returnstate v k m')]
          | none => []
  | .Returnstate v (.Kcall f e C ty k) m =>
      ret "step_returnstate" (.ExprState f (C (.Eval v ty)) k e m)
  | .Returnstate _ _ _ => []
  | .Stuckstate => []

class ImmSafeDecisions (ge : Csem.genv) [ExternalCalls] : Type where
  decideImmSafe (e : Csem.env) (k : kind) (a : expr) (m : Mem) :
    Decidable (imm_safe ge e k a m)

omit [ExternalCalls] in
private theorem listNorepet_of_nodup {A : Type} {l : List A}
    (h : l.Nodup) : ListNorepet l := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
      cases h with
      | cons hnot htail =>
          exact .cons (fun ha => hnot a ha rfl) (ih htail)

omit [ExternalCalls] in
private theorem nodup_of_listNorepet {A : Type} {l : List A}
    (h : ListNorepet l) : l.Nodup := by
  induction h with
  | nil => exact .nil
  | cons hnot htail ih =>
      exact .cons (fun a ha heq => by subst a; exact hnot ha) ih

private theorem state_sound (w : World) (f : function) (s : statement) (k : cont)
    (e : Csem.env) (m : Mem) (rule : String) (t : Trace) (S' : state)
    (h : transition.TR rule t S' ∈
      do_step ge do_external_function do_inline_assembly w (.State f s k e m)) :
    Csem.step ge (.State f s k e m) t S' := by
  cases s <;> cases k <;> simp [do_step, ret] at h
  all_goals
    repeat
      first
      | split at h <;> simp_all
  all_goals
    first
    | rcases h with ⟨rfl, rfl, rfl⟩
      right
      constructor <;> simp_all [is_call_cont]
    | contradiction

private theorem expr_value_sound (w : World) (f : function) (a : expr) (k : cont)
    (e : Csem.env) (m : Mem) (v : Val) (ty : Ctypes.type)
    (rule : String) (t : Trace) (S' : state)
    (hv : is_val a = some (v, ty))
    (h : transition.TR rule t S' ∈
      do_step ge do_external_function do_inline_assembly w
        (.ExprState f a k e m)) :
    Csem.step ge (.ExprState f a k e m) t S' := by
  rw [is_val_inv hv] at h ⊢
  cases k with
  | Kdo k =>
      simp [do_step, is_val, ret] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      exact Or.inr (.step_do_2 f v ty k e m)
  | Kifthenelse s₁ s₂ k =>
      cases hb : bool_val v ty m with
      | none => simp [do_step, is_val, hb] at h
      | some b =>
          simp [do_step, is_val, hb, ret] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          exact Or.inr (.step_ifthenelse_2 f v ty s₁ s₂ k e m b hb)
  | Kwhile1 x s k =>
      cases hb : bool_val v ty m with
      | none => simp [do_step, is_val, hb] at h
      | some b =>
          cases b <;> simp [do_step, is_val, hb, ret] at h
          · rcases h with ⟨rfl, rfl, rfl⟩
            exact Or.inr (.step_while_false f v ty x s k e m hb)
          · rcases h with ⟨rfl, rfl, rfl⟩
            exact Or.inr (.step_while_true f v ty x s k e m hb)
  | Kdowhile2 x s k =>
      cases hb : bool_val v ty m with
      | none => simp [do_step, is_val, hb] at h
      | some b =>
          cases b <;> simp [do_step, is_val, hb, ret] at h
          · rcases h with ⟨rfl, rfl, rfl⟩
            exact Or.inr (.step_dowhile_false f v ty x s k e m hb)
          · rcases h with ⟨rfl, rfl, rfl⟩
            exact Or.inr (.step_dowhile_true f v ty x s k e m hb)
  | Kfor2 a₂ a₃ s k =>
      cases hb : bool_val v ty m with
      | none => simp [do_step, is_val, hb] at h
      | some b =>
          cases b <;> simp [do_step, is_val, hb, ret] at h
          · rcases h with ⟨rfl, rfl, rfl⟩
            exact Or.inr (.step_for_false f v ty a₂ a₃ s k e m hb)
          · rcases h with ⟨rfl, rfl, rfl⟩
            exact Or.inr (.step_for_true f v ty a₂ a₃ s k e m hb)
  | Kreturn k =>
      cases hc : sem_cast v ty f.fn_return m with
      | none => simp [do_step, is_val, hc] at h
      | some v' =>
          cases hf : Mem.free_list m (blocks_of_env ge e) with
          | none => simp [do_step, is_val, hc, hf] at h
          | some m' =>
              simp [do_step, is_val, hc, hf, ret] at h
              rcases h with ⟨rfl, rfl, rfl⟩
              exact Or.inr (.step_return_2 f v ty k e m v' m' hc hf)
  | Kswitch1 sl k =>
      cases hs : sem_switch_arg v ty with
      | none => simp [do_step, is_val, hs] at h
      | some n =>
          simp [do_step, is_val, hs, ret] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          exact Or.inr (.step_expr_switch f ty sl k e m v n hs)
  | Kstop => simp [do_step, is_val] at h
  | Kseq s k => simp [do_step, is_val] at h
  | Kwhile2 x s k => simp [do_step, is_val] at h
  | Kdowhile1 x s k => simp [do_step, is_val] at h
  | Kfor3 a₂ a₃ s k => simp [do_step, is_val] at h
  | Kfor4 a₂ a₃ s k => simp [do_step, is_val] at h
  | Kswitch2 k => simp [do_step, is_val] at h
  | Kcall f' e' C ty' k => simp [do_step, is_val] at h

include do_external_function_sound do_external_function_complete
  do_inline_assembly_sound do_inline_assembly_complete in
private theorem expr_reduct_sound [ImmSafeDecisions ge]
    (w : World) (f : function) (a : expr) (k : cont)
    (e : Csem.env) (m : Mem) (rule : String) (t : Trace) (S' : state)
    (hv : is_val a = none)
    (h : transition.TR rule t S' ∈
      do_step ge do_external_function do_inline_assembly w
        (.ExprState f a k e m)) :
    Csem.step ge (.ExprState f a k e m) t S' ∨
      (t = E0 ∧ S' = .Stuckstate ∧
        can_crash_world ge w (.ExprState f a k e m)) := by
  have hm : transition.TR rule t S' ∈
      (step_expr ge do_external_function do_inline_assembly e w .RV a m).map
        (expr_final_state f k e) := by
    simpa [do_step, hv] using h
  rcases List.mem_map.mp hm with ⟨⟨C, rd⟩, hin, heq⟩
  obtain ⟨a', k', hctx, ha, hok⟩ :=
    (step_expr_sound ge do_external_function do_inline_assembly
      do_external_function_sound do_external_function_complete
      do_inline_assembly_sound do_inline_assembly_complete e w a .RV m).1
      C rd hin
  subst a
  cases rd with
  | Lred r l' m' =>
      cases k' with
      | LV =>
          cases heq
          left
          left
          exact .step_lred C f a' k e m l' m' hok hctx
      | RV => simp [reduction_ok] at hok
  | Rred r r' m' tr =>
      cases k' with
      | LV => simp [reduction_ok] at hok
      | RV =>
          rcases hok with ⟨hred, w', htrace⟩
          cases heq
          left
          left
          exact .step_rred C f a' k e m t r' m' hred hctx
  | Callred r fd args ty m' =>
      cases k' with
      | LV => simp [reduction_ok] at hok
      | RV =>
          rcases hok with ⟨hred, rfl⟩
          cases heq
          left
          left
          exact .step_call C f a' k e m' fd args ty hred hctx
  | Stuckred =>
      cases heq
      cases k' with
      | LV =>
          letI : Decidable (imm_safe ge e .LV a' m) :=
            ImmSafeDecisions.decideImmSafe e .LV a' m
          cases not_imm_safe_t ge e w hctx hok with
          | inl hstuck => exact Or.inl hstuck
          | inr hcrash => exact Or.inr ⟨rfl, rfl, hcrash⟩
      | RV =>
          letI : Decidable (imm_safe ge e .RV a' m) :=
            ImmSafeDecisions.decideImmSafe e .RV a' m
          cases not_imm_safe_t ge e w hctx hok with
          | inl hstuck => exact Or.inl hstuck
          | inr hcrash => exact Or.inr ⟨rfl, rfl, hcrash⟩

include do_external_function_sound do_inline_assembly_sound in
private theorem callstate_sound (w : World) (fd : fundef) (vargs : List Val)
    (k : cont) (m : Mem) (rule : String) (t : Trace) (S' : state)
    (h : transition.TR rule t S' ∈
      do_step ge do_external_function do_inline_assembly w
        (.Callstate fd vargs k m)) :
    Csem.step ge (.Callstate fd vargs k m) t S' := by
  cases fd with
  | Internal f =>
      by_cases hn : List.Nodup
          (var_names f.fn_params ++ var_names f.fn_vars)
      · cases ha : do_alloc_variables ge empty_env m
            (f.fn_params ++ f.fn_vars) with
        | mk e₁ m₁ =>
            cases hb : sem_bind_parameters ge w e₁ m₁ f.fn_params vargs with
            | none => simp [do_step, hn, ha, hb] at h
            | some m₂ =>
                simp [do_step, hn, ha, hb, ret] at h
                rcases h with ⟨rfl, rfl, rfl⟩
                right
                apply Csem.sstep.step_internal_function f vargs k m e₁ m₁ m₂
                  (listNorepet_of_nodup hn)
                · have halloc := do_alloc_variables_sound ge
                      (f.fn_params ++ f.fn_vars) empty_env m
                  simpa [ha] using halloc
                · exact sem_bind_parameters_sound ge hb
      · simp [do_step, hn] at h
  | External ef targs tres cc =>
      cases hx : do_external ge do_external_function do_inline_assembly ef w
          vargs m with
      | none => simp [do_step, hx] at h
      | some result =>
          rcases result with ⟨w', tr, vres, m'⟩
          simp [do_step, hx] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          right
          apply Csem.sstep.step_external_function ef targs tres cc vargs k m
            vres t m'
          exact (do_ef_external_sound ge do_external_function
            do_inline_assembly do_external_function_sound
            do_inline_assembly_sound hx).1

private theorem returnstate_sound (w : World) (v : Val) (k : cont) (m : Mem)
    (rule : String) (t : Trace) (S' : state)
    (h : transition.TR rule t S' ∈
      do_step ge do_external_function do_inline_assembly
        w (.Returnstate v k m)) :
    Csem.step ge (.Returnstate v k m) t S' := by
  cases k <;> simp [do_step, ret] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  right
  constructor

include do_external_function_sound do_external_function_complete
  do_inline_assembly_sound do_inline_assembly_complete in
theorem do_step_sound [ImmSafeDecisions ge]
    (w : World) (S : state) (rule : String) (t : Trace) (S' : state)
    (h : transition.TR rule t S' ∈
      do_step ge do_external_function do_inline_assembly w S) :
    Csem.step ge S t S' ∨
      (t = E0 ∧ S' = .Stuckstate ∧ can_crash_world ge w S) := by
  cases S with
  | State f s k e m =>
      left
      exact state_sound ge do_external_function do_inline_assembly
        w f s k e m rule t S' h
  | ExprState f a k e m =>
      cases hv : is_val a with
      | some p =>
          rcases p with ⟨v, ty⟩
          left
          exact expr_value_sound ge do_external_function do_inline_assembly
            w f a k e m v ty rule t S' hv h
      | none =>
          exact expr_reduct_sound ge do_external_function do_inline_assembly
            do_external_function_sound do_external_function_complete
            do_inline_assembly_sound do_inline_assembly_complete
            w f a k e m rule t S' hv h
  | Callstate fd vargs k m =>
      left
      exact callstate_sound ge do_external_function do_inline_assembly
        do_external_function_sound do_inline_assembly_sound
        w fd vargs k m rule t S' h
  | Returnstate v k m =>
      left
      exact returnstate_sound ge do_external_function do_inline_assembly
        w v k m rule t S' h
  | Stuckstate => simp [do_step] at h

omit [ExternalCalls] in
private theorem context_value_or_not (b : expr) {kfrom kto : kind}
    {C : expr → expr} (hctx : context kfrom kto C) :
    (kfrom = kto ∧ C = id) ∨ is_val (C b) = none := by
  cases hctx
  case ctx_top => exact Or.inl ⟨rfl, rfl⟩
  all_goals exact Or.inr rfl

theorem estep_not_val {f : function} {a : expr} {k : cont}
    {e : Csem.env} {m : Mem} {t : Trace} {S : state}
    (h : Csem.estep ge (.ExprState f a k e m) t S) :
    is_val a = none := by
  cases h with
  | step_lred C f a₀ k e m a' m' hred hctx =>
      cases context_value_or_not a₀ hctx with
      | inl htop =>
          exact False.elim (kind.noConfusion htop.1)
      | inr hnot => exact hnot
  | step_rred C f a₀ k e m tr a' m' hred hctx =>
      cases context_value_or_not a₀ hctx with
      | inl htop =>
          rw [htop.2]
          cases hred <;> rfl
      | inr hnot => exact hnot
  | step_call C f a₀ k e m fd vargs ty hred hctx =>
      cases context_value_or_not a₀ hctx with
      | inl htop =>
          rw [htop.2]
          cases hred <;> rfl
      | inr hnot => exact hnot
  | step_stuck C f a₀ k e m K hctx hunsafe =>
      cases context_value_or_not a₀ hctx with
      | inl htop =>
          cases K with
          | LV => exact False.elim (kind.noConfusion htop.1)
          | RV =>
              rw [htop.2]
              cases a₀ <;> simp [is_val]
              · exact False.elim (hunsafe (.imm_safe_val _ _ _))
      | inr hnot => exact hnot

include do_external_function_sound do_external_function_complete
  do_inline_assembly_sound do_inline_assembly_complete in
private theorem estep_complete {w w' : World} {S S' : state} {t : Trace}
    (htrace : PossibleTrace w t w') (hstep : Csem.estep ge S t S') :
    ∃ rule, transition.TR rule t S' ∈
      do_step ge do_external_function do_inline_assembly w S := by
  cases hstep with
  | step_lred C f a k e m a' m' hred hctx =>
      have hnot := estep_not_val ge
        (Csem.estep.step_lred C f a k e m a' m' hred hctx)
      obtain ⟨rule, htop⟩ := lred_topred ge do_external_function
        do_inline_assembly e w hred
      have hin₀ : (id, reduction.Lred rule a' m') ∈
          step_expr ge do_external_function do_inline_assembly e w .LV a m := by
        rw [htop]
        simp [topred]
      have hin := step_expr_context ge do_external_function do_inline_assembly
        e w hctx a m id (.Lred rule a' m') hin₀
      refine ⟨rule, ?_⟩
      simp only [do_step, hnot]
      apply List.mem_map.mpr
      refine ⟨((fun x => C x), .Lred rule a' m'), hin, ?_⟩
      rfl
  | step_rred C f a k e m tr a' m' hred hctx =>
      have hnot := estep_not_val ge
        (Csem.estep.step_rred C f a k e m t a' m' hred hctx)
      obtain ⟨rule, htop⟩ := rred_topred ge do_external_function
        do_inline_assembly do_external_function_complete
        do_inline_assembly_complete e w hred htrace
      have hin₀ : (id, reduction.Rred rule a' m' t) ∈
          step_expr ge do_external_function do_inline_assembly e w .RV a m := by
        rw [htop]
        simp [topred]
      have hin := step_expr_context ge do_external_function do_inline_assembly
        e w hctx a m id (.Rred rule a' m' t) hin₀
      refine ⟨rule, ?_⟩
      simp only [do_step, hnot]
      apply List.mem_map.mpr
      refine ⟨((fun x => C x), .Rred rule a' m' t), hin, ?_⟩
      rfl
  | step_call C f a k e m fd vargs ty hred hctx =>
      have hnot := estep_not_val ge
        (Csem.estep.step_call C f a k e m fd vargs ty hred hctx)
      obtain ⟨rule, htop⟩ := callred_topred ge do_external_function
        do_inline_assembly e w hred
      have hin₀ : (id, reduction.Callred rule fd vargs ty m) ∈
          step_expr ge do_external_function do_inline_assembly e w .RV a m := by
        rw [htop]
        simp [topred]
      have hin := step_expr_context ge do_external_function do_inline_assembly
        e w hctx a m id (.Callred rule fd vargs ty m) hin₀
      refine ⟨rule, ?_⟩
      simp only [do_step, hnot]
      apply List.mem_map.mpr
      refine ⟨((fun x => C x), .Callred rule fd vargs ty m), hin, ?_⟩
      rfl
  | step_stuck C f a k e m K hctx hunsafe =>
      have hnot := estep_not_val ge
        (Csem.estep.step_stuck C f a k e m K hctx hunsafe)
      have hunsafe_t : ¬ imm_safe_t ge e w K a m := by
        intro hs
        exact hunsafe (imm_safe_t_imm_safe ge e w hs)
      obtain ⟨C', hin⟩ := not_imm_safe_stuck_red ge
        do_external_function do_inline_assembly do_external_function_sound
        do_external_function_complete do_inline_assembly_sound
        do_inline_assembly_complete e w hctx hunsafe_t
      refine ⟨"step_stuck", ?_⟩
      simp only [do_step, hnot]
      apply List.mem_map.mpr
      exact ⟨(C', .Stuckred), hin, rfl⟩

include do_external_function_complete do_inline_assembly_complete in
private theorem sstep_complete {w w' : World} {S S' : state} {t : Trace}
    (htrace : PossibleTrace w t w') (hstep : Csem.sstep ge S t S') :
    ∃ rule, transition.TR rule t S' ∈
      do_step ge do_external_function do_inline_assembly w S := by
  cases hstep <;> simp [do_step, ret, is_val, *]
  case step_skip_or_continue_while =>
    rcases ‹_ = statement.Sskip ∨ _ = statement.Scontinue› with rfl | rfl <;>
      simp
  case step_skip_or_continue_dowhile =>
    rcases ‹_ = statement.Sskip ∨ _ = statement.Scontinue› with rfl | rfl <;>
      simp
  case step_for_start =>
    have hnskip := ‹_ ≠ statement.Sskip›
    rw [show is_skip _ = isFalse hnskip from Subsingleton.elim _ _]
    simp
  case step_for => simp [is_skip]
  case step_skip_or_continue_for3 =>
    rcases ‹_ = statement.Sskip ∨ _ = statement.Scontinue› with rfl | rfl <;>
      simp
  case step_skip_call f k e m m' hcall hfree =>
    cases k <;> simp [is_call_cont] at hcall ⊢
  case step_skip_break_switch =>
    rcases ‹_ = statement.Sskip ∨ _ = statement.Sbreak› with rfl | rfl <;>
      simp
  case step_internal_function =>
    constructor
    · exact nodup_of_listNorepet ‹ListNorepet _›
    · rw [do_alloc_variables_complete ge ‹alloc_variables _ _ _ _ _ _›]
      rw [sem_bind_parameters_complete ge ‹bind_parameters _ _ _ _ _ _›]
      simp
  case step_external_function =>
    have hx := do_ef_external_complete ge do_external_function
      do_inline_assembly do_external_function_complete
      do_inline_assembly_complete ‹external_call _ _ _ _ _ _ _› htrace
    rw [hx]
    simp

include do_external_function_sound do_external_function_complete
  do_inline_assembly_sound do_inline_assembly_complete in
theorem do_step_complete {w : World} {S : state} {t : Trace} {S' : state}
    {w' : World} (htrace : PossibleTrace w t w')
    (hstep : Csem.step ge S t S') :
    ∃ rule, transition.TR rule t S' ∈
      do_step ge do_external_function do_inline_assembly w S := by
  cases hstep with
  | inl he =>
      exact estep_complete ge do_external_function do_inline_assembly
        do_external_function_sound do_external_function_complete
        do_inline_assembly_sound do_inline_assembly_complete htrace he
  | inr hs =>
      exact sstep_complete ge do_external_function do_inline_assembly
        do_external_function_complete do_inline_assembly_complete htrace hs

end STATE_EXEC

def do_initial_state (p : program) : Option (Csem.genv × state) := do
  let ge := Csem.globalenv p
  let m₀ ← Genv.init_mem (Ctypes.program_of_program p)
  let b ← Genv.find_symbol ge.genv_genv p.prog_main
  let f ← Genv.find_funct_ptr ge.genv_genv b
  if type_of_fundef f = .Tfunction [] type_int32s cc_default then
    some (ge, .Callstate f [] .Kstop m₀)
  else none

def at_final_state : state → Option Int32
  | .Returnstate (.Vint r) .Kstop _ => some r
  | _ => none

end Cexec
end LCC
