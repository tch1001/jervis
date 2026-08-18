/-
  LCC — Lean C Compiler
  Port of CompCert `common/Globalenvs.v`.

  This first slice provides symbol environments and the lookup-facing part of
  global environments.  Construction of global environments and initial
  memories follows in later slices.
-/
import LCC.Common.Memory
import LCC.Common.Linking

namespace LCC

/-! ## Symbol environments -/

namespace Senv

/-- `Globalenvs.Senv.t`: the symbol-only view of a global environment. -/
structure T where
  find_symbol : Ident → Option Block
  public_symbol : Ident → Bool
  invert_symbol : Block → Option Ident
  block_is_volatile : Block → Bool
  nextblock : Block
  find_symbol_injective : ∀ {id₁ id₂ b},
    find_symbol id₁ = some b → find_symbol id₂ = some b → id₁ = id₂
  invert_find_symbol : ∀ {id b}, invert_symbol b = some id → find_symbol id = some b
  find_invert_symbol : ∀ {id b}, find_symbol id = some b → invert_symbol b = some id
  public_symbol_exists : ∀ {id}, public_symbol id = true → ∃ b, find_symbol id = some b
  find_symbol_below : ∀ {id b}, find_symbol id = some b → Pos.lt b nextblock
  block_is_volatile_below : ∀ {b}, block_is_volatile b = true → Pos.lt b nextblock

/-- `Senv.symbol_address`. -/
def symbol_address (ge : T) (id : Ident) (ofs : Ptrofs) : Val :=
  match ge.find_symbol id with
  | some b => .Vptr b ofs
  | none => .Vundef

/-- `Senv.shift_symbol_address`. -/
theorem shift_symbol_address (ge : T) (id : Ident) (ofs delta : Ptrofs) :
    symbol_address ge id (POfs.add ofs delta) =
      Val.offset_ptr (symbol_address ge id ofs) delta := by
  cases h : ge.find_symbol id <;> simp [symbol_address, Val.offset_ptr, h]

/-- `Senv.equiv`: observational equivalence of symbol environments. -/
def equiv (se₁ se₂ : T) : Prop :=
  (∀ id, se₂.find_symbol id = se₁.find_symbol id) ∧
  (∀ id, se₂.public_symbol id = se₁.public_symbol id) ∧
  (∀ b, se₂.block_is_volatile b = se₁.block_is_volatile b)

end Senv

/-! ## Global environments: representation and lookup operations -/

namespace Genv

universe u

/-- `Globalenvs.Genv.t`.  Proof fields preserve the range and injectivity
    invariants maintained by CompCert's `add_global`. -/
structure T (F : Type u) (V : Type u) where
  genv_public : List Ident
  genv_symb : PTree.t Block
  genv_defs : PTree.t (Globdef F V)
  genv_next : Block
  genv_symb_range : ∀ {id b}, PTree.get id genv_symb = some b → Pos.lt b genv_next
  genv_defs_range : ∀ {b g}, PTree.get b genv_defs = some g → Pos.lt b genv_next
  genv_vars_inj : ∀ {id₁ id₂ b},
    PTree.get id₁ genv_symb = some b →
    PTree.get id₂ genv_symb = some b → id₁ = id₂

variable {F V : Type u}

/-- `Genv.find_symbol`. -/
def find_symbol (ge : T F V) (id : Ident) : Option Block :=
  PTree.get id ge.genv_symb

/-- `Genv.symbol_address`. -/
def symbol_address (ge : T F V) (id : Ident) (ofs : Ptrofs) : Val :=
  match find_symbol ge id with
  | some b => .Vptr b ofs
  | none => .Vundef

/-- `Genv.public_symbol`. -/
def public_symbol (ge : T F V) (id : Ident) : Bool :=
  (find_symbol ge id).isSome && ge.genv_public.contains id

/-- `Genv.find_def`. -/
def find_def (ge : T F V) (b : Block) : Option (Globdef F V) :=
  PTree.get b ge.genv_defs

/-- `Genv.find_funct_ptr`. -/
def find_funct_ptr (ge : T F V) (b : Block) : Option F :=
  match find_def ge b with
  | some (.Gfun f) => some f
  | _ => none

/-- `Genv.find_funct`. -/
def find_funct (ge : T F V) (v : Val) : Option F :=
  match v with
  | .Vptr b ofs => if ofs = POfs.zero then find_funct_ptr ge b else none
  | _ => none

/-- `Genv.invert_symbol`. -/
def invert_symbol (ge : T F V) (b : Block) : Option Ident :=
  PTree.fold (fun result id b' => if b = b' then some id else result)
    ge.genv_symb none

/-- `Genv.find_var_info`. -/
def find_var_info (ge : T F V) (b : Block) : Option (Globvar V) :=
  match find_def ge b with
  | some (.Gvar gv) => some gv
  | _ => none

/-- `Genv.block_is_volatile`. -/
def block_is_volatile (ge : T F V) (b : Block) : Bool :=
  match find_var_info ge b with
  | some gv => gv.gvar_volatile
  | none => false

/-! ### Construction -/

/-- `Genv.add_global`: assign the current fresh block to one definition. -/
def add_global (ge : T F V) (idg : Ident × Globdef F V) : T F V where
  genv_public := ge.genv_public
  genv_symb := PTree.set idg.1 ge.genv_next ge.genv_symb
  genv_defs := PTree.set ge.genv_next idg.2 ge.genv_defs
  genv_next := ge.genv_next.succ
  genv_symb_range := by
    intro id b h
    rw [PTree.gsspec] at h
    split at h
    · cases h; exact Pos.lt_succ _
    · exact Pos.lt_trans_succ (ge.genv_symb_range h)
  genv_defs_range := by
    intro b g h
    rw [PTree.gsspec] at h
    split at h
    · rename_i he
      subst b
      exact Pos.lt_succ _
    · exact Pos.lt_trans_succ (ge.genv_defs_range h)
  genv_vars_inj := by
    intro id₁ id₂ b h₁ h₂
    rw [PTree.gsspec] at h₁ h₂
    by_cases e₁ : id₁ = idg.1 <;> by_cases e₂ : id₂ = idg.1
    · exact e₁.trans e₂.symm
    · simp [e₁, e₂] at h₁ h₂
      subst b
      exact absurd (ge.genv_symb_range h₂) (Pos.lt_irrefl _)
    · simp [e₁, e₂] at h₁ h₂
      subst b
      exact absurd (ge.genv_symb_range h₁) (Pos.lt_irrefl _)
    · simp [e₁, e₂] at h₁ h₂
      exact ge.genv_vars_inj h₁ h₂

/-- `Genv.add_globals`. -/
def add_globals (ge : T F V) (gl : List (Ident × Globdef F V)) : T F V :=
  gl.foldl add_global ge

/-- `Genv.add_globals_app`. -/
theorem add_globals_append (ge : T F V) (gl₁ gl₂ : List (Ident × Globdef F V)) :
    add_globals ge (gl₁ ++ gl₂) = add_globals (add_globals ge gl₁) gl₂ := by
  simp [add_globals, List.foldl_append]

/-- `Genv.empty_genv`. -/
def empty_genv (pub : List Ident) : T F V where
  genv_public := pub
  genv_symb := PTree.empty _
  genv_defs := PTree.empty _
  genv_next := .xH
  genv_symb_range := by simp
  genv_defs_range := by simp
  genv_vars_inj := by simp

/-- `Genv.globalenv`. -/
def globalenv (p : Program F V) : T F V :=
  add_globals (empty_genv p.prog_public) p.prog_defs

/-! ### Proof principles for `add_globals` -/

/-- `Genv.add_globals_preserves`. -/
theorem add_globals_preserves (P : T F V → Prop)
    (gl : List (Ident × Globdef F V)) (ge : T F V)
    (step : ∀ ge id g, P ge → (id, g) ∈ gl → P (add_global ge (id, g)))
    (base : P ge) : P (add_globals ge gl) := by
  induction gl generalizing ge with
  | nil => exact base
  | cons idg gl ih =>
    simp only [add_globals, List.foldl_cons]
    apply ih (ge := add_global ge idg)
    · intro ge' id g hp hmem
      exact step ge' id g hp (List.mem_cons_of_mem idg hmem)
    · obtain ⟨id, g⟩ := idg
      exact step ge id g base (List.Mem.head _)

/-- `Genv.add_globals_ensures`. -/
theorem add_globals_ensures (P : T F V → Prop)
    {id : Ident} {g : Globdef F V} {gl : List (Ident × Globdef F V)}
    (ge : T F V)
    (preserve : ∀ ge id' g', P ge → (id', g') ∈ gl →
      P (add_global ge (id', g')))
    (ensure : ∀ ge, P (add_global ge (id, g)))
    (hmem : (id, g) ∈ gl) : P (add_globals ge gl) := by
  induction gl generalizing ge with
  | nil => simp at hmem
  | cons idg gl ih =>
    simp only [add_globals, List.foldl_cons]
    rcases List.mem_cons.mp hmem with heq | htail
    · subst idg
      apply add_globals_preserves P gl (add_global ge (id, g))
      · intro ge' id' g' hp hm
        exact preserve ge' id' g' hp (List.mem_cons_of_mem _ hm)
      · exact ensure ge
    · apply ih (ge := add_global ge idg)
      · intro ge' id' g' hp hm
        exact preserve ge' id' g' hp (List.mem_cons_of_mem _ hm)
      · exact htail

/-- `Genv.add_globals_unique_preserves`: when `id` does not occur in a
    global list, a property preserved by additions at other identifiers
    survives the whole list. -/
theorem add_globals_unique_preserves (P : T F V → Prop) (id : Ident)
    (gl : List (Ident × Globdef F V)) (ge : T F V)
    (step : ∀ ge id' g, P ge → (id', g) ∈ gl → id' ≠ id →
      P (add_global ge (id', g)))
    (hnot : id ∉ gl.map Prod.fst) (base : P ge) :
    P (add_globals ge gl) := by
  induction gl generalizing ge with
  | nil => exact base
  | cons idg gl ih =>
      obtain ⟨id', g⟩ := idg
      simp only [List.map_cons, List.mem_cons, not_or] at hnot
      simp only [add_globals, List.foldl_cons]
      apply ih (ge := add_global ge (id', g))
      · intro ge' id'' g' hp hmem hne
        exact step ge' id'' g' hp (List.mem_cons_of_mem _ hmem) hne
      · exact hnot.2
      · apply step ge id' g base (List.Mem.head _)
        exact fun heq => hnot.1 heq.symm

/-- `Genv.add_globals_unique_ensures`: an occurrence of `(id,g)` establishes
    a property that all later, differently named globals preserve. -/
theorem add_globals_unique_ensures (P : T F V → Prop)
    (gl₁ : List (Ident × Globdef F V)) (id : Ident) (g : Globdef F V)
    (gl₂ : List (Ident × Globdef F V)) (ge : T F V)
    (step : ∀ ge id' g', P ge → (id', g') ∈ gl₂ → id' ≠ id →
      P (add_global ge (id', g')))
    (ensure : ∀ ge, P (add_global ge (id, g)))
    (hnot : id ∉ gl₂.map Prod.fst) :
    P (add_globals ge (gl₁ ++ (id, g) :: gl₂)) := by
  rw [add_globals_append]
  simp only [add_globals, List.foldl_cons]
  exact add_globals_unique_preserves P id gl₂
    (add_global (add_globals ge gl₁) (id, g)) step hnot
    (ensure (add_globals ge gl₁))

/-- The suffix following an occurrence in a duplicate-free definition list
    cannot contain that occurrence's identifier (`Genv.in_norepet_unique`). -/
theorem in_norepet_unique {id : Ident} {g : Globdef F V}
    {gl : List (Ident × Globdef F V)} (hmem : (id, g) ∈ gl)
    (hnodup : (gl.map Prod.fst).Nodup) :
    ∃ gl₁ gl₂, gl = gl₁ ++ (id, g) :: gl₂ ∧ id ∉ gl₂.map Prod.fst := by
  induction gl with
  | nil => simp at hmem
  | cons idg gl ih =>
      obtain ⟨id', g'⟩ := idg
      simp only [List.map_cons, List.nodup_cons] at hnodup
      obtain ⟨hhead, htail⟩ := hnodup
      rcases List.mem_cons.mp hmem with heq | hrest
      · cases heq
        exact ⟨[], gl, rfl, hhead⟩
      · obtain ⟨gl₁, gl₂, heq, hnot⟩ := ih hrest htail
        exact ⟨(id', g') :: gl₁, gl₂, by simp [heq], hnot⟩

/-- `Genv.add_globals_norepet_ensures`: the duplicate-free specialization
    of the unique occurrence proof principle. -/
theorem add_globals_norepet_ensures (P : T F V → Prop)
    (id : Ident) (g : Globdef F V) (gl : List (Ident × Globdef F V))
    (ge : T F V)
    (step : ∀ ge id' g', P ge → (id', g') ∈ gl → id' ≠ id →
      P (add_global ge (id', g')))
    (ensure : ∀ ge, P (add_global ge (id, g)))
    (hmem : (id, g) ∈ gl) (hnodup : (gl.map Prod.fst).Nodup) :
    P (add_globals ge gl) := by
  obtain ⟨gl₁, gl₂, rfl, hnot⟩ := in_norepet_unique hmem hnodup
  apply add_globals_unique_ensures P gl₁ id g gl₂ ge
  · intro ge' id' g' hp hin hne
    apply step ge' id' g' hp
    · exact List.mem_append_right gl₁ (List.mem_cons_of_mem _ hin)
    · exact hne
  · exact ensure
  · exact hnot

/-- `Genv.genv_next_add_globals`. -/
theorem genv_next_add_globals (gl : List (Ident × Globdef F V)) (ge : T F V) :
    (add_globals ge gl).genv_next =
      gl.foldl (fun next _ => next.succ) ge.genv_next := by
  induction gl generalizing ge with
  | nil => rfl
  | cons idg gl ih =>
    simp only [add_globals, List.foldl_cons]
    exact ih (add_global ge idg)

/-- `Genv.advance_next`: advance a fresh-block counter once per global. -/
def advance_next (gl : List (Ident × Globdef F V)) (x : Pos) : Pos :=
  gl.foldl (fun next _ => next.succ) x

/-- `Genv.advance_next_le`: advancing across globals never decreases the
    fresh-block counter. -/
theorem advance_next_le (gl : List (Ident × Globdef F V)) (x : Pos) :
    Pos.le x (advance_next gl x) := by
  induction gl generalizing x with
  | nil => exact Pos.le_refl _
  | cons g gl ih =>
      unfold advance_next
      simp only [List.foldl_cons]
      exact Pos.le_trans (Pos.le_succ x) (by
        simpa only [advance_next] using ih x.succ)

/-- `Genv.genv_public_add_globals`. -/
theorem genv_public_add_globals (gl : List (Ident × Globdef F V)) (ge : T F V) :
    (add_globals ge gl).genv_public = ge.genv_public := by
  induction gl generalizing ge with
  | nil => rfl
  | cons idg gl ih =>
    simp only [add_globals, List.foldl_cons]
    exact ih (add_global ge idg)

/-- `Genv.globalenv_public`. -/
@[simp] theorem globalenv_public (p : Program F V) :
    (globalenv p).genv_public = p.prog_public := by
  exact genv_public_add_globals p.prog_defs (empty_genv p.prog_public)

/-- `Genv.public_symbol_exists`. -/
theorem public_symbol_exists {ge : T F V} {id : Ident}
    (h : public_symbol ge id = true) : ∃ b, find_symbol ge id = some b := by
  simp only [public_symbol, Bool.and_eq_true, Option.isSome_iff_exists] at h
  exact h.1

/-- `Genv.shift_symbol_address`. -/
theorem shift_symbol_address (ge : T F V) (id : Ident) (ofs delta : Ptrofs) :
    symbol_address ge id (POfs.add ofs delta) =
      Val.offset_ptr (symbol_address ge id ofs) delta := by
  cases h : find_symbol ge id <;> simp [symbol_address, Val.offset_ptr, h]

/-- `Genv.shift_symbol_address_32` (vacuous for the configured 64-bit
    target). -/
theorem shift_symbol_address_32 (ge : T F V) (id : Ident) (ofs : Ptrofs)
    (n : Int32) (hptr : Archi.ptr64 = false) :
    symbol_address ge id (POfs.add ofs (POfs.of_int n)) =
      Val.add (symbol_address ge id ofs) (.Vint n) :=
  absurd hptr (by decide)

/-- `Genv.shift_symbol_address_64`. -/
theorem shift_symbol_address_64 (ge : T F V) (id : Ident) (ofs : Ptrofs)
    (n : Int64) (_hptr : Archi.ptr64 = true) :
    symbol_address ge id (POfs.add ofs (POfs.of_int64 n)) =
      Val.addl (symbol_address ge id ofs) (.Vlong n) := by
  cases h : find_symbol ge id <;>
    simp [symbol_address, Val.addl, h, Archi.ptr64]

/-- `Genv.find_funct_inv`. -/
theorem find_funct_inv {ge : T F V} {v : Val} {f : F}
    (h : find_funct ge v = some f) : ∃ b, v = .Vptr b POfs.zero := by
  cases v <;> simp [find_funct] at h
  next b ofs =>
    exact ⟨b, by rw [h.1]⟩

/-- `Genv.find_funct_find_funct_ptr`. -/
@[simp] theorem find_funct_find_funct_ptr (ge : T F V) (b : Block) :
    find_funct ge (.Vptr b POfs.zero) = find_funct_ptr ge b := by
  simp [find_funct]

/-- `Genv.find_funct_ptr_iff`. -/
theorem find_funct_ptr_iff {ge : T F V} {b : Block} {f : F} :
    find_funct_ptr ge b = some f ↔ find_def ge b = some (.Gfun f) := by
  cases h : find_def ge b with
  | none => simp [find_funct_ptr, h]
  | some gd => cases gd <;> simp [find_funct_ptr, h]

/-- `Genv.find_var_info_iff`. -/
theorem find_var_info_iff {ge : T F V} {b : Block} {gv : Globvar V} :
    find_var_info ge b = some gv ↔ find_def ge b = some (.Gvar gv) := by
  cases h : find_def ge b with
  | none => simp [find_var_info, h]
  | some gd => cases gd <;> simp [find_var_info, h]

private theorem find_def_symbol_fold
    (l : List (Ident × Globdef F V)) (dm : PTree.t (Globdef F V))
    (ge : T F V)
    (hrel : ∀ id g, PTree.get id dm = some g ↔
      ∃ b, find_symbol ge id = some b ∧ find_def ge b = some g) :
    ∀ id g,
      PTree.get id (l.foldl (fun m idg => PTree.set idg.1 idg.2 m) dm) = some g ↔
      ∃ b, find_symbol (add_globals ge l) id = some b ∧
        find_def (add_globals ge l) b = some g := by
  induction l generalizing dm ge with
  | nil => exact hrel
  | cons idg l ih =>
      obtain ⟨id', g'⟩ := idg
      simp only [List.foldl_cons]
      apply ih (dm := PTree.set id' g' dm) (ge := add_global ge (id', g'))
      intro id g
      by_cases hid : id = id'
      · subst id'
        constructor
        · intro hget
          rw [PTree.gss] at hget
          cases hget
          refine ⟨ge.genv_next, ?_, ?_⟩
          · exact PTree.gss _ _ _
          · exact PTree.gss _ _ _
        · rintro ⟨b, hs, hd⟩
          change PTree.get id (PTree.set id g' dm) = some g
          rw [PTree.gss]
          change PTree.get id (PTree.set id ge.genv_next ge.genv_symb) = some b at hs
          rw [PTree.gss] at hs
          cases hs
          change PTree.get ge.genv_next
            (PTree.set ge.genv_next g' ge.genv_defs) = some g at hd
          rw [PTree.gss] at hd
          exact hd
      · constructor
        · intro hget
          have hold : PTree.get id dm = some g := by
            rwa [PTree.gso id id' g' dm hid] at hget
          obtain ⟨b, hs, hd⟩ := (hrel id g).mp hold
          have hb : b ≠ ge.genv_next := Pos.lt_ne (ge.genv_symb_range hs)
          refine ⟨b, ?_, ?_⟩
          · change PTree.get id (PTree.set id' ge.genv_next ge.genv_symb) = some b
            rw [PTree.gso id id' ge.genv_next ge.genv_symb hid]
            exact hs
          · change PTree.get b (PTree.set ge.genv_next g' ge.genv_defs) = some g
            rw [PTree.gso b ge.genv_next g' ge.genv_defs hb]
            exact hd
        · rintro ⟨b, hs, hd⟩
          have hsold : find_symbol ge id = some b := by
            change PTree.get id (PTree.set id' ge.genv_next ge.genv_symb) = some b at hs
            rwa [PTree.gso id id' ge.genv_next ge.genv_symb hid] at hs
          have hb : b ≠ ge.genv_next := Pos.lt_ne (ge.genv_symb_range hsold)
          have hdold : find_def ge b = some g := by
            change PTree.get b (PTree.set ge.genv_next g' ge.genv_defs) = some g at hd
            rwa [PTree.gso b ge.genv_next g' ge.genv_defs hb] at hd
          rw [PTree.gso id id' g' dm hid]
          exact (hrel id g).mpr ⟨b, hsold, hdold⟩

/-! ### Lookup and construction properties -/

/-- `Genv.find_def_symbol`: the association-list definition map and the
    address-based global environment describe exactly the same definitions. -/
theorem find_def_symbol (p : Program F V) {id : Ident} {g : Globdef F V} :
    PTree.get id (prog_defmap p) = some g ↔
      ∃ b, find_symbol (globalenv p) id = some b ∧
        find_def (globalenv p) b = some g := by
  unfold prog_defmap PTree.of_list globalenv
  apply find_def_symbol_fold p.prog_defs (PTree.empty _) (empty_genv p.prog_public)
  intro id' g'
  simp [find_symbol, find_def, empty_genv]

/-- Every definition name occurring in a program receives a symbol block. -/
theorem find_symbol_exists (p : Program F V) {id : Ident} {g : Globdef F V}
    (h : (id, g) ∈ p.prog_defs) :
    ∃ b, find_symbol (globalenv p) id = some b := by
  unfold globalenv
  apply add_globals_ensures
      (P := fun ge => ∃ b, find_symbol ge id = some b)
      (id := id) (g := g)
  · intro ge id' g' hp _
    by_cases e : id = id'
    · subst id'
      exact ⟨ge.genv_next, by simp [find_symbol, add_global, PTree.gss]⟩
    · obtain ⟨b, hb⟩ := hp
      refine ⟨b, ?_⟩
      change PTree.get id (PTree.set id' ge.genv_next ge.genv_symb) = some b
      rw [PTree.gso id id' ge.genv_next ge.genv_symb e]
      exact hb
  · intro ge
    exact ⟨ge.genv_next, by simp [find_symbol, add_global, PTree.gss]⟩
  · exact h

/-- A symbol found in a constructed environment came from a program name. -/
theorem find_symbol_inversion (p : Program F V) {id : Ident} {b : Block}
    (h : find_symbol (globalenv p) id = some b) :
    id ∈ prog_defs_names p := by
  unfold globalenv at h
  apply add_globals_preserves
      (P := fun ge => find_symbol ge id = some b → id ∈ prog_defs_names p)
      (gl := p.prog_defs) (ge := empty_genv p.prog_public)
  · intro ge id' g' hp hmem hadd
    rw [show find_symbol (add_global ge (id', g')) id =
        PTree.get id (PTree.set id' ge.genv_next ge.genv_symb) from rfl,
      PTree.gsspec] at hadd
    split at hadd
    · rename_i e
      subst id'
      exact List.mem_map.mpr ⟨(id, g'), hmem, rfl⟩
    · exact hp hadd
  · intro hempty
    simp [find_symbol, empty_genv] at hempty
  · exact h

/-- A definition found by block came from one of the program's definitions. -/
theorem find_def_inversion (p : Program F V) {b : Block} {g : Globdef F V}
    (h : find_def (globalenv p) b = some g) :
    ∃ id, (id, g) ∈ p.prog_defs := by
  unfold globalenv at h
  apply add_globals_preserves
      (P := fun ge => find_def ge b = some g → ∃ id, (id, g) ∈ p.prog_defs)
      (gl := p.prog_defs) (ge := empty_genv p.prog_public)
  · intro ge id' g' hp hmem hadd
    rw [show find_def (add_global ge (id', g')) b =
        PTree.get b (PTree.set ge.genv_next g' ge.genv_defs) from rfl,
      PTree.gsspec] at hadd
    split at hadd
    · cases hadd
      exact ⟨id', hmem⟩
    · exact hp hadd
  · intro hempty
    simp [find_def, empty_genv] at hempty
  · exact h

theorem find_funct_ptr_inversion (p : Program F V) {b : Block} {f : F}
    (h : find_funct_ptr (globalenv p) b = some f) :
    ∃ id, (id, Globdef.Gfun f) ∈ p.prog_defs :=
  find_def_inversion p (find_funct_ptr_iff.mp h)

theorem find_funct_inversion (p : Program F V) {v : Val} {f : F}
    (h : find_funct (globalenv p) v = some f) :
    ∃ id, (id, Globdef.Gfun f) ∈ p.prog_defs := by
  obtain ⟨b, rfl⟩ := find_funct_inv h
  exact find_funct_ptr_inversion p h

/-- `Genv.find_funct_ptr_prop`: every function property established over the
    program definition list also holds of a function found by block. -/
theorem find_funct_ptr_prop (P : F → Prop) (p : Program F V)
    {b : Block} {f : F}
    (hall : ∀ id f, (id, Globdef.Gfun f) ∈ p.prog_defs → P f)
    (hfind : find_funct_ptr (globalenv p) b = some f) : P f := by
  obtain ⟨id, hin⟩ := find_funct_ptr_inversion p hfind
  exact hall id f hin

/-- `Genv.find_funct_prop`: the value-addressed lookup form of
    `find_funct_ptr_prop`. -/
theorem find_funct_prop (P : F → Prop) (p : Program F V)
    {v : Val} {f : F}
    (hall : ∀ id f, (id, Globdef.Gfun f) ∈ p.prog_defs → P f)
    (hfind : find_funct (globalenv p) v = some f) : P f := by
  obtain ⟨id, hin⟩ := find_funct_inversion p hfind
  exact hall id f hin

private theorem invert_fold_sound (ge : T F V) (b : Block)
    (l : List (Ident × Block)) (acc : Option Ident)
    (hl : ∀ kv ∈ l, PTree.get kv.1 ge.genv_symb = some kv.2)
    (ha : ∀ id, acc = some id → find_symbol ge id = some b) :
    ∀ id,
      l.foldl (fun result p => if b = p.2 then some p.1 else result) acc = some id →
      find_symbol ge id = some b := by
  induction l generalizing acc with
  | nil => exact ha
  | cons kv l ih =>
    simp only [List.foldl_cons]
    apply ih
    · intro p hp
      exact hl p (List.mem_cons_of_mem kv hp)
    · intro id hacc
      split at hacc
      · rename_i he
        cases hacc
        change PTree.get kv.1 ge.genv_symb = some b
        rw [he]
        exact hl kv (List.Mem.head _)
      · exact ha id hacc

/-- Inverting a symbol block can only return its associated identifier. -/
theorem invert_find_symbol {ge : T F V} {id : Ident} {b : Block}
    (h : invert_symbol ge b = some id) : find_symbol ge id = some b := by
  rw [invert_symbol, PTree.fold_spec] at h
  apply invert_fold_sound ge b (PTree.elements ge.genv_symb) none
  · intro kv hmem
    exact PTree.elements_complete ge.genv_symb kv.1 kv.2 hmem
  · intro id hnone
    contradiction
  · exact h

private theorem invert_fold_preserves (ge : T F V) (id : Ident) (b : Block)
    (l : List (Ident × Block))
    (hl : ∀ kv ∈ l, PTree.get kv.1 ge.genv_symb = some kv.2)
    (hid : find_symbol ge id = some b) :
    l.foldl (fun result p => if b = p.2 then some p.1 else result) (some id) = some id := by
  induction l with
  | nil => rfl
  | cons kv l ih =>
    simp only [List.foldl_cons]
    have htail : ∀ p ∈ l, PTree.get p.1 ge.genv_symb = some p.2 := by
      intro p hp
      exact hl p (List.mem_cons_of_mem kv hp)
    split
    · rename_i he
      have hkv := hl kv (List.Mem.head _)
      rw [← he] at hkv
      have : kv.1 = id := ge.genv_vars_inj hkv hid
      subst id
      exact ih htail
    · exact ih htail

private theorem invert_fold_complete (ge : T F V) (id : Ident) (b : Block)
    (l : List (Ident × Block)) (acc : Option Ident)
    (hl : ∀ kv ∈ l, PTree.get kv.1 ge.genv_symb = some kv.2)
    (hid : find_symbol ge id = some b) (hmem : (id, b) ∈ l) :
    l.foldl (fun result p => if b = p.2 then some p.1 else result) acc = some id := by
  induction l generalizing acc with
  | nil => simp at hmem
  | cons kv l ih =>
    rcases List.mem_cons.mp hmem with he | ht
    · subst kv
      simp only [List.foldl_cons]
      apply invert_fold_preserves ge id b l
      · intro p hp
        exact hl p (List.mem_cons_of_mem _ hp)
      · exact hid
    · simp only [List.foldl_cons]
      apply ih
      · intro p hp
        exact hl p (List.mem_cons_of_mem kv hp)
      · exact ht

/-- Every symbol lookup is inverted by `invert_symbol`. -/
theorem find_invert_symbol {ge : T F V} {id : Ident} {b : Block}
    (h : find_symbol ge id = some b) : invert_symbol ge b = some id := by
  rw [invert_symbol, PTree.fold_spec]
  apply invert_fold_complete ge id b (PTree.elements ge.genv_symb) none
  · intro kv hmem
    exact PTree.elements_complete ge.genv_symb kv.1 kv.2 hmem
  · exact h
  · exact PTree.elements_correct ge.genv_symb id b h

/-- `Genv.global_addresses_distinct`. -/
theorem global_addresses_distinct {ge : T F V} {id₁ id₂ : Ident} {b₁ b₂ : Block}
    (hne : id₁ ≠ id₂) (h₁ : find_symbol ge id₁ = some b₁)
    (h₂ : find_symbol ge id₂ = some b₂) : b₁ ≠ b₂ := by
  intro h
  subst b₂
  exact hne (ge.genv_vars_inj h₁ h₂)

/-- `Genv.block_is_volatile_below`. -/
theorem block_is_volatile_below {ge : T F V} {b : Block}
    (h : block_is_volatile ge b = true) : Pos.lt b ge.genv_next := by
  simp only [block_is_volatile] at h
  split at h
  next gv heq =>
    have hd : find_def ge b = some (.Gvar gv) := find_var_info_iff.mp heq
    exact ge.genv_defs_range hd
  next => contradiction

/-- Forget definitions and retain the symbol-facing environment. -/
def to_senv (ge : T F V) : Senv.T where
  find_symbol := find_symbol ge
  public_symbol := public_symbol ge
  invert_symbol := invert_symbol ge
  block_is_volatile := block_is_volatile ge
  nextblock := ge.genv_next
  find_symbol_injective := ge.genv_vars_inj
  invert_find_symbol := invert_find_symbol
  find_invert_symbol := find_invert_symbol
  public_symbol_exists := public_symbol_exists
  find_symbol_below := ge.genv_symb_range
  block_is_volatile_below := block_is_volatile_below

/-! ### Construction of the initial memory -/

private def store_zeros_loop (m : Mem) (b : Block) (p : Int) : Nat → Option Mem
  | 0 => some m
  | n + 1 => do
      let m' ← Mem.store .Mint8unsigned m b p Vzero
      store_zeros_loop m' b (p + 1) n

/-- Store `n` zero bytes starting at `(b,p)`; nonpositive sizes do nothing. -/
def store_zeros (m : Mem) (b : Block) (p n : Int) : Option Mem :=
  store_zeros_loop m b p n.toNat

/-- Store one item of global-variable initialization data. -/
def store_init_data (ge : T F V) (m : Mem) (b : Block) (p : Int) :
    InitData → Option Mem
  | .Init_int8 n => Mem.store .Mint8unsigned m b p (.Vint n)
  | .Init_int16 n => Mem.store .Mint16unsigned m b p (.Vint n)
  | .Init_int32 n => Mem.store .Mint32 m b p (.Vint n)
  | .Init_int64 n => Mem.store .Mint64 m b p (.Vlong n)
  | .Init_float32 n => Mem.store .Mfloat32 m b p (.Vsingle n)
  | .Init_float64 n => Mem.store .Mfloat64 m b p (.Vfloat n)
  | .Init_addrof symb ofs => do
      let b' ← find_symbol ge symb
      Mem.store Mptr m b p (.Vptr b' ofs)
  | .Init_space _ => some m

/-- Store a sequence of initialization items at consecutive offsets. -/
def store_init_data_list (ge : T F V) (b : Block) :
    Mem → Int → List InitData → Option Mem
  | m, _, [] => some m
  | m, p, i :: il => do
      let m' ← store_init_data ge m b p i
      store_init_data_list ge b m' (p + init_data_size i) il

/-- Final permission assigned to a global variable. -/
def perm_globvar (gv : Globvar V) : Permission :=
  if gv.gvar_volatile then .Nonempty
  else if gv.gvar_readonly then .Readable
  else .Writable

/-! ### Characterization predicates for initialized globals -/

/-- `Globalenvs.readbytes_as_zero`: every byte range contained in the given
    interval reads back as concrete zero bytes. -/
def readbytes_as_zero (m : Mem) (b : Block) (ofs len : Int) : Prop :=
  ∀ p (n : Nat), ofs ≤ p → p + (n : Int) ≤ ofs + len →
    Mem.loadbytes m b p (n : Int) = some (List.replicate n (.Byte 0#8))

private theorem readbytes_as_zero_unchanged {P : Block → Int → Prop}
    {m m' : Mem} {b : Block} {ofs len : Int}
    (hz : readbytes_as_zero m b ofs len) (hu : Mem.unchanged_on P m m')
    (hp : ∀ i, ofs ≤ i → i < ofs + len → P b i) :
    readbytes_as_zero m' b ofs len := by
  intro p n hleft hright
  by_cases hn : n = 0
  · subst n
    simpa using Mem.loadbytes_empty m' b p 0 (by omega)
  · have hload := hz p n hleft hright
    have hr := Mem.loadbytes_range_perm m b p (n : Int)
      (List.replicate n (.Byte 0#8)) hload
    have hread : Mem.perm m b p .Cur .Readable := hr p (by
      constructor
      · omega
      · push_cast
        omega)
    have hv := Mem.perm_valid_block m b p .Cur .Readable hread
    rw [Mem.loadbytes_unchanged_on_1 hu hv]
    · exact hload
    · intro i hi₁ hi₂
      apply hp i
      · omega
      · omega

private theorem loadbytes_unchanged_on_forward {P : Block → Int → Prop}
    {m m' : Mem} {b : Block} {ofs n : Int} {bytes : List Memval}
    (hload : Mem.loadbytes m b ofs n = some bytes)
    (hu : Mem.unchanged_on P m m')
    (hp : ∀ i, ofs ≤ i → i < ofs + n → P b i) :
    Mem.loadbytes m' b ofs n = some bytes := by
  by_cases hn : n ≤ 0
  · have hempty := Mem.loadbytes_empty m b ofs n hn
    rw [hempty] at hload
    cases hload
    exact Mem.loadbytes_empty m' b ofs n hn
  · have hr := Mem.loadbytes_range_perm m b ofs n bytes hload
    have hread : Mem.perm m b ofs .Cur .Readable := hr ofs (by omega)
    have hv := Mem.perm_valid_block m b ofs .Cur .Readable hread
    rw [Mem.loadbytes_unchanged_on_1 hu hv hp]
    exact hload

/-- `Globalenvs.bytes_of_init_data`: the concrete memory bytes/fragments
    denoted by one initializer. -/
def bytes_of_init_data (ge : T F V) : InitData → List Memval
  | .Init_int8 n => inj_bytes (encode_int 1 (I32.unsigned n))
  | .Init_int16 n => inj_bytes (encode_int 2 (I32.unsigned n))
  | .Init_int32 n => inj_bytes (encode_int 4 (I32.unsigned n))
  | .Init_int64 n => inj_bytes (encode_int 8 (I64.unsigned n))
  | .Init_float32 n =>
      inj_bytes (encode_int 4 (I32.unsigned (Float32'.to_bits n)))
  | .Init_float64 n =>
      inj_bytes (encode_int 8 (I64.unsigned (Float.to_bits n)))
  | .Init_space n => List.replicate n.toNat (.Byte 0#8)
  | .Init_addrof id ofs =>
      match find_symbol ge id with
      | some b => inj_value (if Archi.ptr64 then .Q64 else .Q32) (.Vptr b ofs)
      | none => List.replicate (if Archi.ptr64 then 8 else 4) .Undef

/-- `Globalenvs.bytes_of_init_data_list`. -/
def bytes_of_init_data_list (ge : T F V) : List InitData → List Memval
  | [] => []
  | i :: il => bytes_of_init_data ge i ++ bytes_of_init_data_list ge il

/-- `Globalenvs.init_data_size_addrof`. -/
@[simp] theorem init_data_size_addrof (id : Ident) (ofs : Ptrofs) :
    init_data_size (.Init_addrof id ofs) = size_chunk Mptr := by
  simp [init_data_size, size_chunk_Mptr, Archi.ptr64]

/-- The concrete encoding of one initializer has exactly its declared size. -/
theorem bytes_of_init_data_length (ge : T F V) (i : InitData) :
    (bytes_of_init_data ge i).length = (init_data_size i).toNat := by
  cases i with
  | Init_int8 n => simp [bytes_of_init_data, init_data_size, inj_bytes, encode_int_length]
  | Init_int16 n => simp [bytes_of_init_data, init_data_size, inj_bytes, encode_int_length]
  | Init_int32 n => simp [bytes_of_init_data, init_data_size, inj_bytes, encode_int_length]
  | Init_int64 n => simp [bytes_of_init_data, init_data_size, inj_bytes, encode_int_length]
  | Init_float32 n => simp [bytes_of_init_data, init_data_size, inj_bytes, encode_int_length]
  | Init_float64 n => simp [bytes_of_init_data, init_data_size, inj_bytes, encode_int_length]
  | Init_space n =>
      cases n <;> simp [bytes_of_init_data, init_data_size]
  | Init_addrof id ofs =>
      simp only [bytes_of_init_data, init_data_size, Archi.ptr64, if_true]
      split <;> simp [length_inj_value, size_quantity_nat]

/-- `Globalenvs.store_init_data_loadbytes`: storing one initializer over a
    zero-filled region produces exactly its concrete byte representation. -/
theorem store_init_data_loadbytes (ge : T F V) {m m' : Mem} {b : Block}
    {p : Int} {i : InitData} (h : store_init_data ge m b p i = some m')
    (hz : readbytes_as_zero m b p (init_data_size i)) :
    Mem.loadbytes m' b p (init_data_size i) =
      some (bytes_of_init_data ge i) := by
  cases i with
  | Init_int8 n =>
      simpa [store_init_data, init_data_size, bytes_of_init_data,
        encode_val, size_chunk, Vzero] using
        (Mem.loadbytes_store_same .Mint8unsigned m b p (.Vint n) m' h)
  | Init_int16 n =>
      simpa [store_init_data, init_data_size, bytes_of_init_data,
        encode_val, size_chunk] using
        (Mem.loadbytes_store_same .Mint16unsigned m b p (.Vint n) m' h)
  | Init_int32 n =>
      simpa [store_init_data, init_data_size, bytes_of_init_data,
        encode_val, size_chunk] using
        (Mem.loadbytes_store_same .Mint32 m b p (.Vint n) m' h)
  | Init_int64 n =>
      simpa [store_init_data, init_data_size, bytes_of_init_data,
        encode_val, size_chunk] using
        (Mem.loadbytes_store_same .Mint64 m b p (.Vlong n) m' h)
  | Init_float32 n =>
      simpa [store_init_data, init_data_size, bytes_of_init_data,
        encode_val, size_chunk] using
        (Mem.loadbytes_store_same .Mfloat32 m b p (.Vsingle n) m' h)
  | Init_float64 n =>
      simpa [store_init_data, init_data_size, bytes_of_init_data,
        encode_val, size_chunk] using
        (Mem.loadbytes_store_same .Mfloat64 m b p (.Vfloat n) m' h)
  | Init_space n =>
      simp only [store_init_data] at h
      cases h
      by_cases hn : 0 ≤ n
      · have hread := hz p n.toNat (Int.le_refl p) (by
          rw [Int.toNat_of_nonneg hn]
          simp only [init_data_size]
          omega)
        simpa [init_data_size, bytes_of_init_data, Int.max_eq_left hn,
          Int.toNat_of_nonneg hn] using hread
      · have hn' : n ≤ 0 := by omega
        have hread := hz p 0 (Int.le_refl p) (by
          simp only [init_data_size]
          omega)
        simpa [init_data_size, bytes_of_init_data, Int.max_eq_right hn',
          Int.toNat_of_nonpos hn'] using hread
  | Init_addrof id ofs =>
      simp only [store_init_data] at h
      cases hs : find_symbol ge id with
      | none => simp [hs] at h
      | some b' =>
          simp only [hs] at h
          simpa [bytes_of_init_data, hs, Mptr, Archi.ptr64, encode_val] using
            (Mem.loadbytes_store_same Mptr m b p (.Vptr b' ofs) m' h)

/-- The concatenated encoding has exactly the declared size of the initializer
    list. -/
theorem bytes_of_init_data_list_length (ge : T F V) (il : List InitData) :
    (bytes_of_init_data_list ge il).length = (init_data_list_size il).toNat := by
  induction il with
  | nil => rfl
  | cons i il ih =>
    rw [bytes_of_init_data_list, List.length_append,
      bytes_of_init_data_length, ih]
    have hi := init_data_size_pos i
    have hil := init_data_list_size_pos il
    simp only [init_data_list_size]
    rw [Int.toNat_add hi hil]

/-- Serialization of initializer lists is a list homomorphism. -/
theorem bytes_of_init_data_list_append (ge : T F V) (il₁ il₂ : List InitData) :
    bytes_of_init_data_list ge (il₁ ++ il₂) =
      bytes_of_init_data_list ge il₁ ++ bytes_of_init_data_list ge il₂ := by
  induction il₁ with
  | nil => rfl
  | cons i il ih =>
    simp only [List.cons_append, bytes_of_init_data_list, ih,
      List.append_assoc]

/-- `Globalenvs.read_as_zero`: every aligned load wholly contained in the
    interval returns the zero value appropriate for its chunk. -/
def read_as_zero (m : Mem) (b : Block) (ofs len : Int) : Prop :=
  ∀ chunk p, ofs ≤ p → p + size_chunk chunk ≤ ofs + len →
    align_chunk chunk ∣ p →
    Mem.load chunk m b p = some (match chunk with
      | .Mbool | .Mint8unsigned | .Mint8signed | .Mint16unsigned
      | .Mint16signed | .Mint32 => Vzero
      | .Mint64 => .Vlong 0#64
      | .Mfloat32 => .Vsingle Float32'.zero
      | .Mfloat64 => .Vfloat Float.zero
      | .Many32 | .Many64 => Vundef)

/-- `Globalenvs.read_as_zero_unchanged`: zero-filled load behavior is
    preserved by a memory change that leaves the whole interval untouched. -/
theorem read_as_zero_unchanged {P : Block → Int → Prop} {m m' : Mem}
    {b : Block} {ofs len : Int} (hz : read_as_zero m b ofs len)
    (hu : Mem.unchanged_on P m m')
    (hp : ∀ i, ofs ≤ i → i < ofs + len → P b i) :
    read_as_zero m' b ofs len := by
  intro chunk p hleft hright halign
  apply Mem.load_unchanged_on hu _ (hz chunk p hleft hright halign)
  intro i hi₁ hi₂
  apply hp i
  · omega
  · omega

/-- `Globalenvs.load_store_init_data`: load-level characterization of a
    sequence of initialized data. -/
def load_store_init_data (ge : T F V) (m : Mem) (b : Block) (p : Int) :
    List InitData → Prop
  | [] => True
  | .Init_int8 n :: il =>
      Mem.load .Mint8unsigned m b p = some (.Vint (I32.zero_ext 8 n)) ∧
      load_store_init_data ge m b (p + 1) il
  | .Init_int16 n :: il =>
      Mem.load .Mint16unsigned m b p = some (.Vint (I32.zero_ext 16 n)) ∧
      load_store_init_data ge m b (p + 2) il
  | .Init_int32 n :: il =>
      Mem.load .Mint32 m b p = some (.Vint n) ∧
      load_store_init_data ge m b (p + 4) il
  | .Init_int64 n :: il =>
      Mem.load .Mint64 m b p = some (.Vlong n) ∧
      load_store_init_data ge m b (p + 8) il
  | .Init_float32 n :: il =>
      Mem.load .Mfloat32 m b p = some (.Vsingle n) ∧
      load_store_init_data ge m b (p + 4) il
  | .Init_float64 n :: il =>
      Mem.load .Mfloat64 m b p = some (.Vfloat n) ∧
      load_store_init_data ge m b (p + 8) il
  | .Init_addrof id ofs :: il =>
      (∃ b', find_symbol ge id = some b' ∧ Mem.load Mptr m b p = some (.Vptr b' ofs)) ∧
      load_store_init_data ge m b (p + size_chunk Mptr) il
  | .Init_space n :: il =>
      read_as_zero m b p n ∧
      load_store_init_data ge m b (p + max n 0) il

/-- `load_store_init_data` composes over initializer-list append, with the
    suffix starting exactly after the declared size of the prefix. -/
theorem load_store_init_data_append (ge : T F V) (m : Mem) (b : Block)
    (p : Int) (il₁ il₂ : List InitData) :
    load_store_init_data ge m b p (il₁ ++ il₂) ↔
      load_store_init_data ge m b p il₁ ∧
      load_store_init_data ge m b (p + init_data_list_size il₁) il₂ := by
  induction il₁ generalizing p with
  | nil => simp [load_store_init_data, init_data_list_size]
  | cons i il ih =>
    cases i <;>
      simp only [List.cons_append, load_store_init_data, init_data_list_size,
        ih, init_data_size, size_chunk_Mptr]
    all_goals
      constructor
      · rintro ⟨hhead, htail, hsuffix⟩
        refine ⟨⟨hhead, htail⟩, ?_⟩
        simpa only [Int.add_assoc] using hsuffix
      · rintro ⟨⟨hhead, htail⟩, hsuffix⟩
        refine ⟨hhead, htail, ?_⟩
        simpa only [Int.add_assoc] using hsuffix

/-- `Globalenvs.globals_initialized`: every definition installed in `g` has
    exactly the permissions and contents prescribed by that definition.
    The separate `ge` parameter is the final symbol environment used to
    resolve address initializers, matching Coq's section parameter. -/
def globals_initialized (ge g : T F V) (m : Mem) : Prop :=
  ∀ b gd, find_def g b = some gd → match gd with
  | .Gfun _ =>
      Mem.perm m b 0 .Cur .Nonempty ∧
      ∀ ofs k p, Mem.perm m b ofs k p → ofs = 0 ∧ p = .Nonempty
  | .Gvar v =>
      Mem.range_perm m b 0 (init_data_list_size v.gvar_init) .Cur (perm_globvar v) ∧
      (∀ ofs k p, Mem.perm m b ofs k p →
        0 ≤ ofs ∧ ofs < init_data_list_size v.gvar_init ∧
          perm_order (perm_globvar v) p) ∧
      (v.gvar_volatile = false →
        load_store_init_data ge m b 0 v.gvar_init) ∧
      (v.gvar_volatile = false →
        Mem.loadbytes m b 0 (init_data_list_size v.gvar_init) =
          some (bytes_of_init_data_list ge v.gvar_init))

/-- Function-definition projection of `globals_initialized`. -/
theorem globals_initialized_function {ge : T F V} {m : Mem}
    {g : T F V} (hinit : globals_initialized ge g m) {b : Block} {f : F}
    (hfind : find_funct_ptr g b = some f) :
    Mem.perm m b 0 .Cur .Nonempty ∧
      ∀ ofs k p, Mem.perm m b ofs k p → ofs = 0 ∧ p = .Nonempty := by
  exact hinit b (.Gfun f) (find_funct_ptr_iff.mp hfind)

/-- Variable-definition projection of `globals_initialized`, matching the
    conclusion of CompCert's `init_mem_characterization`. -/
theorem globals_initialized_variable {ge : T F V} {m : Mem}
    {g : T F V} (hinit : globals_initialized ge g m) {b : Block} {v : Globvar V}
    (hfind : find_var_info g b = some v) :
    Mem.range_perm m b 0 (init_data_list_size v.gvar_init) .Cur (perm_globvar v) ∧
    (∀ ofs k p, Mem.perm m b ofs k p →
      0 ≤ ofs ∧ ofs < init_data_list_size v.gvar_init ∧
        perm_order (perm_globvar v) p) ∧
    (v.gvar_volatile = false → load_store_init_data ge m b 0 v.gvar_init) ∧
    (v.gvar_volatile = false →
      Mem.loadbytes m b 0 (init_data_list_size v.gvar_init) =
        some (bytes_of_init_data_list ge v.gvar_init)) := by
  exact hinit b (.Gvar v) (find_var_info_iff.mp hfind)

/-- `Globalenvs.load_store_init_data_invariant`: the characterization depends
    only on loads from the initialized block. -/
theorem load_store_init_data_invariant (ge : T F V) {m m' : Mem} {b : Block}
    (hload : ∀ chunk ofs, Mem.load chunk m' b ofs = Mem.load chunk m b ofs) :
    ∀ il p, load_store_init_data ge m b p il →
      load_store_init_data ge m' b p il := by
  intro il
  induction il with
  | nil => intro p h; trivial
  | cons i il ih =>
    intro p h
    cases i <;> simp only [load_store_init_data] at h ⊢
    all_goals
      obtain ⟨hh, ht⟩ := h
      constructor
      · first
        | simpa only [hload] using hh
        | exact fun chunk q h₁ h₂ ha => by
            rw [hload]
            exact hh chunk q h₁ h₂ ha
      · exact ih _ ht

/-- Allocate and initialize one global definition. -/
def alloc_global (ge : T F V) (m : Mem) :
    Ident × Globdef F V → Option Mem
  | (_, .Gfun _) =>
      let (m₁, b) := Mem.alloc m 0 1
      Mem.drop_perm m₁ b 0 1 .Nonempty
  | (_, .Gvar v) => do
      let init := v.gvar_init
      let sz := init_data_list_size init
      let (m₁, b) := Mem.alloc m 0 sz
      let m₂ ← store_zeros m₁ b 0 sz
      let m₃ ← store_init_data_list ge b m₂ 0 init
      Mem.drop_perm m₃ b 0 sz (perm_globvar v)

/-- Allocate all globals from left to right. -/
def alloc_globals (ge : T F V) :
    Mem → List (Ident × Globdef F V) → Option Mem
  | m, [] => some m
  | m, g :: gl => do
      let m' ← alloc_global ge m g
      alloc_globals ge m' gl

theorem alloc_globals_append (ge : T F V)
    (gl₁ gl₂ : List (Ident × Globdef F V)) (m m₁ : Mem)
    (h : alloc_globals ge m gl₁ = some m₁) :
    alloc_globals ge m₁ gl₂ = alloc_globals ge m (gl₁ ++ gl₂) := by
  induction gl₁ generalizing m with
  | nil =>
    simp [alloc_globals] at h
    subst m₁
    rfl
  | cons g gl ih =>
    simp only [alloc_globals, List.cons_append] at h ⊢
    cases hg : alloc_global ge m g with
    | none => simp [hg] at h
    | some m' =>
      simp only [hg] at h ⊢
      exact ih m' h

/-! Next-block properties of initialization. -/

private theorem store_zeros_loop_nextblock (m : Mem) (b : Block) (p : Int)
    (n : Nat) (m' : Mem) (h : store_zeros_loop m b p n = some m') :
    m'.nextblock = m.nextblock := by
  induction n generalizing m p with
  | zero =>
    simp [store_zeros_loop] at h
    subst m'
    rfl
  | succ n ih =>
    simp only [store_zeros_loop] at h
    cases hs : Mem.store .Mint8unsigned m b p Vzero with
    | none => simp [hs] at h
    | some m₁ =>
      simp only [hs] at h
      rw [ih m₁ (p + 1) h]
      exact Mem.nextblock_store .Mint8unsigned m b p Vzero m₁ hs

theorem store_zeros_nextblock {m m' : Mem} {b : Block} {p n : Int}
    (h : store_zeros m b p n = some m') : m'.nextblock = m.nextblock := by
  exact store_zeros_loop_nextblock m b p n.toNat m' h

theorem store_init_data_nextblock (ge : T F V) {m m' : Mem} {b : Block}
    {p : Int} {i : InitData} (h : store_init_data ge m b p i = some m') :
    m'.nextblock = m.nextblock := by
  cases i with
  | Init_int8 n => exact Mem.nextblock_store _ _ _ _ _ _ h
  | Init_int16 n => exact Mem.nextblock_store _ _ _ _ _ _ h
  | Init_int32 n => exact Mem.nextblock_store _ _ _ _ _ _ h
  | Init_int64 n => exact Mem.nextblock_store _ _ _ _ _ _ h
  | Init_float32 n => exact Mem.nextblock_store _ _ _ _ _ _ h
  | Init_float64 n => exact Mem.nextblock_store _ _ _ _ _ _ h
  | Init_space n =>
    simp [store_init_data] at h
    subst m'
    rfl
  | Init_addrof symb ofs =>
    simp only [store_init_data] at h
    cases hs : find_symbol ge symb with
    | none => simp [hs] at h
    | some b' =>
      simp only [hs] at h
      exact Mem.nextblock_store _ _ _ _ _ _ h

theorem store_init_data_list_nextblock (ge : T F V) {idl : List InitData}
    {b : Block} {m m' : Mem} {p : Int}
    (h : store_init_data_list ge b m p idl = some m') :
    m'.nextblock = m.nextblock := by
  induction idl generalizing m p with
  | nil =>
    simp [store_init_data_list] at h
    subst m'
    rfl
  | cons i idl ih =>
    simp only [store_init_data_list] at h
    cases hs : store_init_data ge m b p i with
    | none => simp [hs] at h
    | some m₁ =>
      simp only [hs] at h
      rw [ih h]
      exact store_init_data_nextblock ge hs

/-! Data preservation during initialization. -/

private theorem store_zeros_loop_unchanged (P : Block → Int → Prop)
    {m m' : Mem} {b : Block} {p : Int} {n : Nat}
    (h : store_zeros_loop m b p n = some m')
    (hout : ∀ i, p ≤ i → i < p + (n : Int) → ¬P b i) :
    Mem.unchanged_on P m m' := by
  induction n generalizing m p with
  | zero =>
    simp [store_zeros_loop] at h
    subst m'
    exact Mem.unchanged_on_refl P m
  | succ n ih =>
    simp only [store_zeros_loop] at h
    cases hs : Mem.store .Mint8unsigned m b p Vzero with
    | none => simp [hs] at h
    | some m₁ =>
      simp only [hs] at h
      apply Mem.unchanged_on_trans (m₂ := m₁)
      · apply Mem.store_unchanged_on P hs
        intro i hi₁ hi₂
        have hi₂' : i < p + 1 := by simpa [size_chunk] using hi₂
        exact hout i hi₁ (by omega)
      · apply ih h
        intro i hi₁ hi₂
        exact hout i (by omega) (by omega)

/-- `Globalenvs.store_zeros_unchanged`. -/
theorem store_zeros_unchanged (P : Block → Int → Prop)
    {m m' : Mem} {b : Block} {p n : Int}
    (h : store_zeros m b p n = some m')
    (hout : ∀ i, p ≤ i → i < p + n → ¬P b i) :
    Mem.unchanged_on P m m' := by
  by_cases hn : 0 ≤ n
  · unfold store_zeros at h
    apply store_zeros_loop_unchanged P h
    intro i hi₁ hi₂
    rw [Int.toNat_of_nonneg hn] at hi₂
    exact hout i hi₁ hi₂
  · have hn0 : n.toNat = 0 := Int.toNat_eq_zero.mpr (by omega)
    unfold store_zeros at h
    rw [hn0] at h
    simp [store_zeros_loop] at h
    subst m'
    exact Mem.unchanged_on_refl P m

private theorem store_zeros_loop_loadbytes {m m' : Mem} {b : Block}
    {p : Int} {n : Nat} (h : store_zeros_loop m b p n = some m') :
    readbytes_as_zero m' b p (n : Int) := by
  induction n generalizing m p with
  | zero =>
      simp only [store_zeros_loop] at h
      cases h
      intro q len hq hlen
      have hlen0 : len = 0 := by
        push_cast at hlen
        omega
      subst len
      simpa using Mem.loadbytes_empty m' b q 0 (by omega)
  | succ n ih =>
      simp only [store_zeros_loop] at h
      cases hs : Mem.store .Mint8unsigned m b p Vzero with
      | none => simp [hs] at h
      | some m₁ =>
          simp only [hs] at h
          have htail := ih h
          intro q len hq hlen
          by_cases hqp : q = p
          · subst q
            cases len with
            | zero =>
                simpa using Mem.loadbytes_empty m' b p 0 (by omega)
            | succ len =>
                let Pfirst : Block → Int → Prop :=
                  fun b' q => b' = b ∧ q = p
                have hu : Mem.unchanged_on Pfirst m₁ m' := by
                  apply store_zeros_loop_unchanged Pfirst h
                  intro i hi₁ _ hpfirst
                  exact (by rcases hpfirst with ⟨_, rfl⟩; omega)
                have hfirst₁ : Mem.loadbytes m₁ b p 1 =
                    some [.Byte 0#8] := by
                  simpa [encode_val, Vzero, I32.unsigned_zero, encode_int,
                    rev_if_be, Archi.big_endian, bytes_of_int, inj_bytes,
                    size_chunk] using
                    (Mem.loadbytes_store_same .Mint8unsigned m b p Vzero m₁ hs)
                have hfirst : Mem.loadbytes m' b p 1 =
                    some [.Byte 0#8] := by
                  apply loadbytes_unchanged_on_forward hfirst₁ hu
                  intro i hi₁ hi₂
                  exact ⟨rfl, by omega⟩
                have hrest : Mem.loadbytes m' b (p + 1) (len : Int) =
                    some (List.replicate len (.Byte 0#8)) := by
                  apply htail (p + 1) len
                  · omega
                  · push_cast at hlen ⊢
                    omega
                simpa [List.replicate_succ, Int.add_comm] using
                  (Mem.loadbytes_concat m' b p 1 (len : Int)
                    [.Byte 0#8] (List.replicate len (.Byte 0#8))
                    hfirst hrest (by omega) (by omega))
          · apply htail q len
            · omega
            · push_cast at hlen ⊢
              omega

/-- `Globalenvs.store_zeros_loadbytes`: the zero-fill operation establishes
    `readbytes_as_zero` over its complete interval. -/
theorem store_zeros_loadbytes {m m' : Mem} {b : Block} {p n : Int}
    (h : store_zeros m b p n = some m') : readbytes_as_zero m' b p n := by
  by_cases hn : 0 ≤ n
  · unfold store_zeros at h
    have hz := store_zeros_loop_loadbytes h
    rwa [Int.toNat_of_nonneg hn] at hz
  · intro q len hq hlen
    push_cast at hlen
    exfalso
    omega

/-- `Globalenvs.store_zeros_read_as_zero`: bytewise zero filling also gives
    the typed-load characterization required by initializer semantics. -/
theorem store_zeros_read_as_zero {m m' : Mem} {b : Block} {p n : Int}
    (h : store_zeros m b p n = some m') : read_as_zero m' b p n := by
  intro chunk q hq₁ hq₂ halign
  have hz := store_zeros_loadbytes h
  have hbytes : Mem.loadbytes m' b q (size_chunk chunk) =
      some (List.replicate (size_chunk_nat chunk) (.Byte 0#8)) := by
    have hread := hz q (size_chunk_nat chunk) hq₁ (by
      rw [← size_chunk_conv]
      exact hq₂)
    simpa [size_chunk_conv] using hread
  rw [Mem.loadbytes_load chunk m' b q _ hbytes halign]
  congr 1
  cases chunk <;> native_decide

/-- `Globalenvs.store_init_data_unchanged`. -/
theorem store_init_data_unchanged (ge : T F V) (P : Block → Int → Prop)
    {b : Block} {i : InitData} {m m' : Mem} {p : Int}
    (h : store_init_data ge m b p i = some m')
    (hout : ∀ ofs, p ≤ ofs → ofs < p + init_data_size i → ¬P b ofs) :
    Mem.unchanged_on P m m' := by
  cases i with
  | Init_space n =>
    simp [store_init_data] at h
    subst m'
    exact Mem.unchanged_on_refl P m
  | Init_addrof id ofs =>
    simp only [store_init_data] at h
    cases hf : find_symbol ge id with
    | none => simp [hf] at h
    | some b' =>
      simp only [hf] at h
      apply Mem.store_unchanged_on P h
      intro q hq₁ hq₂
      apply hout q hq₁
      simpa [init_data_size, size_chunk_Mptr] using hq₂
  | _ =>
    apply Mem.store_unchanged_on P h
    intro q hq₁ hq₂
    apply hout q hq₁
    simpa [init_data_size, size_chunk] using hq₂

/-- `Globalenvs.store_init_data_list_unchanged`. -/
theorem store_init_data_list_unchanged (ge : T F V)
    (P : Block → Int → Prop) {b : Block} {il : List InitData}
    {m m' : Mem} {p : Int}
    (h : store_init_data_list ge b m p il = some m')
    (hout : ∀ ofs, p ≤ ofs → ¬P b ofs) : Mem.unchanged_on P m m' := by
  induction il generalizing m p with
  | nil =>
    simp [store_init_data_list] at h
    subst m'
    exact Mem.unchanged_on_refl P m
  | cons i il ih =>
    simp only [store_init_data_list] at h
    cases hs : store_init_data ge m b p i with
    | none => simp [hs] at h
    | some m₁ =>
      simp only [hs] at h
      apply Mem.unchanged_on_trans (m₂ := m₁)
      · exact store_init_data_unchanged ge P hs
          (fun ofs hofs _ => hout ofs hofs)
      · apply ih h
        intro ofs hofs
        apply hout ofs
        have hi := init_data_size_pos i
        omega

/-- `Globalenvs.store_init_data_list_loadbytes`: after initializing a
    zero-filled global, loading its complete byte range returns the
    concatenated initializer encoding. -/
theorem store_init_data_list_loadbytes (ge : T F V)
    {il : List InitData} {m m' : Mem} {b : Block} {p : Int}
    (h : store_init_data_list ge b m p il = some m')
    (hz : readbytes_as_zero m b p (init_data_list_size il)) :
    Mem.loadbytes m' b p (init_data_list_size il) =
      some (bytes_of_init_data_list ge il) := by
  induction il generalizing m p with
  | nil =>
      simp only [store_init_data_list] at h
      cases h
      simpa [init_data_list_size, bytes_of_init_data_list] using
        (Mem.loadbytes_empty m' b p 0 (by omega))
  | cons i il ih =>
      simp only [store_init_data_list] at h
      cases hs : store_init_data ge m b p i with
      | none => simp [hs] at h
      | some m₁ =>
          simp only [hs] at h
          have hsize_i := init_data_size_pos i
          have hsize_il := init_data_list_size_pos il
          have hzhead : readbytes_as_zero m b p (init_data_size i) := by
            intro q n hq₁ hq₂
            apply hz q n hq₁
            simp only [init_data_list_size]
            omega
          have hhead₁ := store_init_data_loadbytes ge hs hzhead
          let Phead : Block → Int → Prop := fun _ q => q < p + init_data_size i
          have hutail : Mem.unchanged_on Phead m₁ m' := by
            apply store_init_data_list_unchanged ge Phead h
            intro q hq hpq
            omega
          have hhead : Mem.loadbytes m' b p (init_data_size i) =
              some (bytes_of_init_data ge i) := by
            apply loadbytes_unchanged_on_forward hhead₁ hutail
            intro q hq₁ hq₂
            exact hq₂
          have hztail₀ : readbytes_as_zero m b (p + init_data_size i)
              (init_data_list_size il) := by
            intro q n hq₁ hq₂
            apply hz q n (by omega)
            simp only [init_data_list_size]
            omega
          let Ptail : Block → Int → Prop := fun _ q => p + init_data_size i ≤ q
          have huhead : Mem.unchanged_on Ptail m m₁ := by
            apply store_init_data_unchanged ge Ptail hs
            intro q hq₁ hq₂ hpq
            omega
          have hztail : readbytes_as_zero m₁ b (p + init_data_size i)
              (init_data_list_size il) := by
            apply readbytes_as_zero_unchanged hztail₀ huhead
            intro q hq₁ _
            exact hq₁
          have htail := ih h hztail
          simpa only [init_data_list_size, bytes_of_init_data_list] using
            (Mem.loadbytes_concat m' b p (init_data_size i)
              (init_data_list_size il) (bytes_of_init_data ge i)
              (bytes_of_init_data_list ge il) hhead htail hsize_i hsize_il)

/-- `Globalenvs.store_init_data_list_charact`: typed loads from an initialized
    zero-filled region have exactly the values prescribed by the initializer
    list. -/
theorem store_init_data_list_charact (ge : T F V)
    {il : List InitData} {m m' : Mem} {b : Block} {p : Int}
    (h : store_init_data_list ge b m p il = some m')
    (hz : read_as_zero m b p (init_data_list_size il)) :
    load_store_init_data ge m' b p il := by
  have load_after_tail : ∀ (chunk : MemoryChunk) (v : Val)
      (m₀ m₁ m₂ : Mem) (b₀ : Block) (p₀ : Int) (tail : List InitData),
      Mem.store chunk m₀ b₀ p₀ v = some m₁ →
      store_init_data_list ge b₀ m₁ (p₀ + size_chunk chunk) tail = some m₂ →
      Mem.load chunk m₂ b₀ p₀ = some (Val.load_result chunk v) := by
    intro chunk v m₀ m₁ m₂ b₀ p₀ tail hs ht
    let P : Block → Int → Prop := fun _ q => q < p₀ + size_chunk chunk
    have hu : Mem.unchanged_on P m₁ m₂ := by
      apply store_init_data_list_unchanged ge P ht
      intro q hq hpq
      omega
    apply Mem.load_unchanged_on hu
    · intro q _ hq₂
      exact hq₂
    · exact Mem.load_store_same chunk m₀ b₀ p₀ v m₁ hs
  induction il generalizing m p with
  | nil => trivial
  | cons i il ih =>
      simp only [store_init_data_list] at h
      cases hs : store_init_data ge m b p i with
      | none => simp [hs] at h
      | some m₁ =>
          simp only [hs] at h
          have hsize_i := init_data_size_pos i
          have hsize_il := init_data_list_size_pos il
          have hztail₀ : read_as_zero m b (p + init_data_size i)
              (init_data_list_size il) := by
            intro chunk q hq₁ hq₂ halign
            apply hz chunk q (by omega)
            · simp only [init_data_list_size]
              omega
            · exact halign
          let Ptail : Block → Int → Prop := fun _ q => p + init_data_size i ≤ q
          have huhead : Mem.unchanged_on Ptail m m₁ := by
            apply store_init_data_unchanged ge Ptail hs
            intro q hq₁ hq₂ hpq
            omega
          have hztail : read_as_zero m₁ b (p + init_data_size i)
              (init_data_list_size il) := by
            apply read_as_zero_unchanged hztail₀ huhead
            intro q hq₁ _
            exact hq₁
          have htail := ih h hztail
          cases i with
          | Init_int8 n =>
              refine ⟨?_, htail⟩
              simpa [Val.load_result, init_data_size, size_chunk] using
                (load_after_tail .Mint8unsigned (.Vint n) m m₁ m' b p il hs
                  (by simpa [init_data_size, size_chunk] using h))
          | Init_int16 n =>
              refine ⟨?_, htail⟩
              simpa [Val.load_result, init_data_size, size_chunk] using
                (load_after_tail .Mint16unsigned (.Vint n) m m₁ m' b p il hs
                  (by simpa [init_data_size, size_chunk] using h))
          | Init_int32 n =>
              refine ⟨?_, htail⟩
              simpa [Val.load_result, init_data_size, size_chunk] using
                (load_after_tail .Mint32 (.Vint n) m m₁ m' b p il hs
                  (by simpa [init_data_size, size_chunk] using h))
          | Init_int64 n =>
              refine ⟨?_, htail⟩
              simpa [Val.load_result, init_data_size, size_chunk] using
                (load_after_tail .Mint64 (.Vlong n) m m₁ m' b p il hs
                  (by simpa [init_data_size, size_chunk] using h))
          | Init_float32 n =>
              refine ⟨?_, htail⟩
              simpa [Val.load_result, init_data_size, size_chunk] using
                (load_after_tail .Mfloat32 (.Vsingle n) m m₁ m' b p il hs
                  (by simpa [init_data_size, size_chunk] using h))
          | Init_float64 n =>
              refine ⟨?_, htail⟩
              simpa [Val.load_result, init_data_size, size_chunk] using
                (load_after_tail .Mfloat64 (.Vfloat n) m m₁ m' b p il hs
                  (by simpa [init_data_size, size_chunk] using h))
          | Init_space n =>
              simp only [store_init_data] at hs
              cases hs
              refine ⟨?_, htail⟩
              have hzhead : read_as_zero m b p n := by
                intro chunk q hq₁ hq₂ halign
                apply hz chunk q hq₁
                · simp only [init_data_list_size, init_data_size]
                  have hn : n ≤ max n 0 := Int.le_max_left _ _
                  omega
                · exact halign
              let Phead : Block → Int → Prop := fun _ q => q < p + max n 0
              have hutail : Mem.unchanged_on Phead m m' := by
                have hspace : store_init_data_list ge b m (p + max n 0) il =
                    some m' := by
                  simpa [init_data_size] using h
                apply store_init_data_list_unchanged ge Phead hspace
                intro q hq hpq
                omega
              apply read_as_zero_unchanged hzhead hutail
              intro q hq₁ hq₂
              exact (by
                show q < p + max n 0
                have hn : n ≤ max n 0 := Int.le_max_left _ _
                omega)
          | Init_addrof id ofs =>
              refine ⟨?_, htail⟩
              simp only [store_init_data] at hs
              cases hsym : find_symbol ge id with
              | none => simp [hsym] at hs
              | some b' =>
                  simp only [hsym] at hs
                  refine ⟨b', rfl, ?_⟩
                  simpa [Val.load_result, Mptr, Archi.ptr64,
                    init_data_size, size_chunk] using
                    (load_after_tail Mptr (.Vptr b' ofs) m m₁ m' b p il hs
                      (by simpa [init_data_size, size_chunk, Mptr,
                        Archi.ptr64] using h))

theorem alloc_global_nextblock (ge : T F V) {g : Ident × Globdef F V}
    {m m' : Mem} (h : alloc_global ge m g = some m') :
    m'.nextblock = m.nextblock.succ := by
  obtain ⟨id, gd⟩ := g
  cases gd with
  | Gfun f =>
    simp only [alloc_global] at h
    cases ha : Mem.alloc m 0 1 with
    | mk m₁ b =>
      simp only [ha] at h
      rw [Mem.nextblock_drop m₁ b 0 1 .Nonempty m' h]
      exact Mem.nextblock_alloc m 0 1 m₁ b ha
  | Gvar v =>
    simp only [alloc_global] at h
    cases ha : Mem.alloc m 0 (init_data_list_size v.gvar_init) with
    | mk m₁ b =>
      simp only [ha] at h
      cases hz : store_zeros m₁ b 0 (init_data_list_size v.gvar_init) with
      | none => simp [hz] at h
      | some m₂ =>
        simp only [hz] at h
        cases hi : store_init_data_list ge b m₂ 0 v.gvar_init with
        | none => simp [hi] at h
        | some m₃ =>
          change (store_init_data_list ge b m₂ 0 v.gvar_init).bind
            (fun m₃ => Mem.drop_perm m₃ b 0 (init_data_list_size v.gvar_init)
              (perm_globvar v)) = some m' at h
          rw [hi] at h
          simp at h
          rw [Mem.nextblock_drop m₃ b 0 (init_data_list_size v.gvar_init)
                (perm_globvar v) m' h,
              store_init_data_list_nextblock ge hi,
              store_zeros_nextblock hz]
          exact Mem.nextblock_alloc m 0 (init_data_list_size v.gvar_init) m₁ b ha

theorem alloc_globals_nextblock (ge : T F V)
    {gl : List (Ident × Globdef F V)} {m m' : Mem}
    (h : alloc_globals ge m gl = some m') :
    m'.nextblock = gl.foldl (fun next _ => next.succ) m.nextblock := by
  induction gl generalizing m with
  | nil =>
    simp [alloc_globals] at h
    subst m'
    rfl
  | cons g gl ih =>
    simp only [alloc_globals] at h
    cases hg : alloc_global ge m g with
    | none => simp [hg] at h
    | some m₁ =>
      simp only [hg] at h
      rw [ih h, alloc_global_nextblock ge hg]
      rfl

/-! ### Permission preservation during initialization -/

private theorem store_zeros_loop_perm {m m' : Mem} {b b' : Block}
    {p q : Int} {n : Nat} {k : PermKind} {prm : Permission}
    (h : store_zeros_loop m b p n = some m') :
    Mem.perm m b' q k prm ↔ Mem.perm m' b' q k prm := by
  induction n generalizing m p with
  | zero =>
      simp only [store_zeros_loop] at h
      cases h
      rfl
  | succ n ih =>
      simp only [store_zeros_loop] at h
      cases hs : Mem.store .Mint8unsigned m b p Vzero with
      | none => simp [hs] at h
      | some m₁ =>
          simp only [hs] at h
          constructor
          · intro hp
            exact (ih h).mp
              (Mem.perm_store_1 .Mint8unsigned m b p Vzero m₁ hs b' q k prm hp)
          · intro hp
            exact Mem.perm_store_2 .Mint8unsigned m b p Vzero m₁ hs b' q k prm
              ((ih h).mpr hp)

/-- `Globalenvs.store_zeros_perm`: writing the zero-filled staging area does
    not change permissions anywhere. -/
theorem store_zeros_perm {m m' : Mem} {b b' : Block} {p n q : Int}
    {k : PermKind} {prm : Permission}
    (h : store_zeros m b p n = some m') :
    Mem.perm m b' q k prm ↔ Mem.perm m' b' q k prm := by
  exact store_zeros_loop_perm h

/-- `Globalenvs.store_init_data_perm`: storing one initializer preserves all
    memory permissions. -/
theorem store_init_data_perm (ge : T F V) {m m' : Mem} {b b' : Block}
    {p q : Int} {i : InitData} {k : PermKind} {prm : Permission}
    (h : store_init_data ge m b p i = some m') :
    Mem.perm m b' q k prm ↔ Mem.perm m' b' q k prm := by
  have store_perm {chunk : MemoryChunk} {v : Val}
      (hs : Mem.store chunk m b p v = some m') :
      Mem.perm m b' q k prm ↔ Mem.perm m' b' q k prm :=
    ⟨Mem.perm_store_1 chunk m b p v m' hs b' q k prm,
      Mem.perm_store_2 chunk m b p v m' hs b' q k prm⟩
  cases i with
  | Init_int8 n => exact store_perm h
  | Init_int16 n => exact store_perm h
  | Init_int32 n => exact store_perm h
  | Init_int64 n => exact store_perm h
  | Init_float32 n => exact store_perm h
  | Init_float64 n => exact store_perm h
  | Init_space n =>
      simp only [store_init_data] at h
      cases h
      rfl
  | Init_addrof id ofs =>
      simp only [store_init_data] at h
      cases hf : find_symbol ge id with
      | none => simp [hf] at h
      | some b₀ =>
          simp only [hf] at h
          exact store_perm h

/-- `Globalenvs.store_init_data_list_perm`: a complete initializer sequence
    preserves permissions. -/
theorem store_init_data_list_perm (ge : T F V) {il : List InitData}
    {m m' : Mem} {b b' : Block} {p q : Int} {k : PermKind}
    {prm : Permission} (h : store_init_data_list ge b m p il = some m') :
    Mem.perm m b' q k prm ↔ Mem.perm m' b' q k prm := by
  induction il generalizing m p with
  | nil =>
      simp only [store_init_data_list] at h
      cases h
      rfl
  | cons i il ih =>
      simp only [store_init_data_list] at h
      cases hs : store_init_data ge m b p i with
      | none => simp [hs] at h
      | some m₁ =>
          simp only [hs] at h
          exact (store_init_data_perm ge hs).trans (ih h)

/-- `Globalenvs.alloc_global_perm`: allocating one later global preserves the
    permissions of every block that was already valid. -/
theorem alloc_global_perm (ge : T F V) {g : Ident × Globdef F V}
    {m m' : Mem} (h : alloc_global ge m g = some m') {b' : Block}
    (hv : Mem.valid_block m b') {q : Int} {k : PermKind} {prm : Permission} :
    Mem.perm m b' q k prm ↔ Mem.perm m' b' q k prm := by
  obtain ⟨id, gd⟩ := g
  cases gd with
  | Gfun f =>
      simp only [alloc_global] at h
      cases ha : Mem.alloc m 0 1 with
      | mk m₁ b =>
          simp only [ha] at h
          have hne : b' ≠ b := Mem.valid_not_valid_diff m b' b hv
            (Mem.fresh_block_alloc m 0 1 m₁ b ha)
          constructor
          · intro hp
            exact Mem.perm_drop_3 m₁ b 0 1 .Nonempty m' h b' q k prm
              (Or.inl hne)
              (Mem.perm_alloc_1 m 0 1 m₁ b ha b' q k prm hp)
          · intro hp
            exact Mem.perm_alloc_4 m 0 1 m₁ b ha b' q k prm
              (Mem.perm_drop_4 m₁ b 0 1 .Nonempty m' h b' q k prm hp) hne
  | Gvar v =>
      simp only [alloc_global] at h
      cases ha : Mem.alloc m 0 (init_data_list_size v.gvar_init) with
      | mk m₁ b =>
          simp only [ha] at h
          cases hz : store_zeros m₁ b 0 (init_data_list_size v.gvar_init) with
          | none => simp [hz] at h
          | some m₂ =>
              simp only [hz] at h
              cases hi : store_init_data_list ge b m₂ 0 v.gvar_init with
              | none => simp [hi] at h
              | some m₃ =>
                  have hdrop : Mem.drop_perm m₃ b 0
                      (init_data_list_size v.gvar_init) (perm_globvar v) = some m' := by
                    simpa [hz, hi] using h
                  have hne : b' ≠ b := Mem.valid_not_valid_diff m b' b hv
                    (Mem.fresh_block_alloc m 0
                      (init_data_list_size v.gvar_init) m₁ b ha)
                  constructor
                  · intro hp
                    apply Mem.perm_drop_3 m₃ b 0
                      (init_data_list_size v.gvar_init) (perm_globvar v) m' hdrop
                      b' q k prm (Or.inl hne)
                    exact (store_init_data_list_perm ge hi).mp
                      ((store_zeros_perm hz).mp
                        (Mem.perm_alloc_1 m 0
                          (init_data_list_size v.gvar_init) m₁ b ha
                          b' q k prm hp))
                  · intro hp
                    apply Mem.perm_alloc_4 m 0
                      (init_data_list_size v.gvar_init) m₁ b ha
                      b' q k prm _ hne
                    exact (store_zeros_perm hz).mpr
                      ((store_init_data_list_perm ge hi).mpr
                        (Mem.perm_drop_4 m₃ b 0
                          (init_data_list_size v.gvar_init) (perm_globvar v) m' hdrop
                          b' q k prm hp))

/-- `Globalenvs.alloc_globals_perm`: allocating a list of globals preserves
    permissions on the memory that preceded the list. -/
theorem alloc_globals_perm (ge : T F V)
    {gl : List (Ident × Globdef F V)} {m m' : Mem}
    (h : alloc_globals ge m gl = some m') {b : Block}
    (hv : Mem.valid_block m b) {q : Int} {k : PermKind} {prm : Permission} :
    Mem.perm m b q k prm ↔ Mem.perm m' b q k prm := by
  induction gl generalizing m with
  | nil =>
      simp only [alloc_globals] at h
      cases h
      rfl
  | cons g gl ih =>
      simp only [alloc_globals] at h
      cases ha : alloc_global ge m g with
      | none => simp [ha] at h
      | some m₁ =>
          simp only [ha] at h
          have hv₁ : Mem.valid_block m₁ b := by
            unfold Mem.valid_block at hv ⊢
            rw [alloc_global_nextblock ge ha]
            exact Pos.lt_trans_succ hv
          exact (alloc_global_perm ge ha hv).trans (ih h hv₁)

/-- `Globalenvs.alloc_global_unchanged`: allocating and initializing one
    fresh global leaves every previously valid location unchanged. -/
theorem alloc_global_unchanged (ge : T F V) (P : Block → Int → Prop)
    {m m' : Mem} {g : Ident × Globdef F V}
    (h : alloc_global ge m g = some m') : Mem.unchanged_on P m m' := by
  obtain ⟨id, gd⟩ := g
  cases gd with
  | Gfun f =>
      simp only [alloc_global] at h
      cases ha : Mem.alloc m 0 1 with
      | mk m₁ b =>
          simp only [ha] at h
          let Q : Block → Int → Prop := fun b' _ => b' ≠ b
          apply Mem.unchanged_on_implies Q P m m'
          · apply Mem.unchanged_on_trans (m₂ := m₁)
            · exact Mem.alloc_unchanged_on Q ha
            · apply Mem.drop_perm_unchanged_on Q h
              intro _ _ _ hq
              exact hq rfl
          · intro b' ofs _ hv
            exact Mem.valid_not_valid_diff m b' b hv
              (Mem.fresh_block_alloc m 0 1 m₁ b ha)
  | Gvar v =>
      simp only [alloc_global] at h
      cases ha : Mem.alloc m 0 (init_data_list_size v.gvar_init) with
      | mk m₁ b =>
          simp only [ha] at h
          cases hz : store_zeros m₁ b 0 (init_data_list_size v.gvar_init) with
          | none => simp [hz] at h
          | some m₂ =>
              cases hi : store_init_data_list ge b m₂ 0 v.gvar_init with
              | none => simp [hz, hi] at h
              | some m₃ =>
                  have hdrop : Mem.drop_perm m₃ b 0
                      (init_data_list_size v.gvar_init) (perm_globvar v) = some m' := by
                    simpa [hz, hi] using h
                  let Q : Block → Int → Prop := fun b' _ => b' ≠ b
                  apply Mem.unchanged_on_implies Q P m m'
                  · apply Mem.unchanged_on_trans (m₂ := m₁)
                    · exact Mem.alloc_unchanged_on Q ha
                    · apply Mem.unchanged_on_trans (m₂ := m₂)
                      · apply store_zeros_unchanged Q hz
                        intro _ _ _ hq
                        exact hq rfl
                      · apply Mem.unchanged_on_trans (m₂ := m₃)
                        · apply store_init_data_list_unchanged ge Q hi
                          intro _ _ hq
                          exact hq rfl
                        · apply Mem.drop_perm_unchanged_on Q hdrop
                          intro _ _ _ hq
                          exact hq rfl
                  · intro b' ofs _ hv
                    exact Mem.valid_not_valid_diff m b' b hv
                      (Mem.fresh_block_alloc m 0
                        (init_data_list_size v.gvar_init) m₁ b ha)

/-- `Globalenvs.alloc_globals_unchanged`: allocation of an entire global list
    preserves all locations in the starting memory. -/
theorem alloc_globals_unchanged (ge : T F V) (P : Block → Int → Prop)
    {gl : List (Ident × Globdef F V)} {m m' : Mem}
    (h : alloc_globals ge m gl = some m') : Mem.unchanged_on P m m' := by
  induction gl generalizing m with
  | nil =>
      simp only [alloc_globals] at h
      cases h
      exact Mem.unchanged_on_refl P m'
  | cons g gl ih =>
      simp only [alloc_globals] at h
      cases ha : alloc_global ge m g with
      | none => simp [ha] at h
      | some m₁ =>
          simp only [ha] at h
          exact Mem.unchanged_on_trans (alloc_global_unchanged ge P ha) (ih h)

/-- `Globalenvs.alloc_global_initialized`: one lockstep environment/memory
    allocation preserves all old globals and establishes the exact permission
    and content characterization for the newly allocated global. -/
theorem alloc_global_initialized (symGe g : T F V) {m m' : Mem}
    {id : Ident} {gd : Globdef F V}
    (hnext : g.genv_next = m.nextblock)
    (halloc : alloc_global symGe m (id, gd) = some m')
    (hinit : globals_initialized symGe g m) :
    globals_initialized symGe (add_global g (id, gd)) m' ∧
      (add_global g (id, gd)).genv_next = m'.nextblock := by
  constructor
  · intro b gd' hfind
    change PTree.get b (PTree.set g.genv_next gd g.genv_defs) = some gd' at hfind
    rw [PTree.gsspec] at hfind
    by_cases hb : b = g.genv_next
    · rw [if_pos hb] at hfind
      cases hfind
      subst b
      cases gd with
      | Gfun f =>
          simp only [alloc_global] at halloc
          cases ha : Mem.alloc m 0 1 with
          | mk m₁ bnew =>
              simp only [ha] at halloc
              have hbnew : g.genv_next = bnew :=
                hnext.trans (Mem.alloc_result m 0 1 m₁ bnew ha).symm
              rw [hbnew]
              constructor
              · exact Mem.perm_drop_1 m₁ bnew 0 1 .Nonempty m' halloc
                  0 .Cur ⟨by omega, by omega⟩
              · intro ofs k p hperm
                have hbefore := Mem.perm_drop_4 m₁ bnew 0 1 .Nonempty m'
                  halloc bnew ofs k p hperm
                have hrange := Mem.perm_alloc_3 m 0 1 m₁ bnew ha ofs k p hbefore
                have hord := Mem.perm_drop_2 m₁ bnew 0 1 .Nonempty m'
                  halloc ofs k p hrange hperm
                constructor
                · omega
                · cases hord <;> rfl
      | Gvar v =>
          simp only [alloc_global] at halloc
          cases ha : Mem.alloc m 0 (init_data_list_size v.gvar_init) with
          | mk m₁ bnew =>
              simp only [ha] at halloc
              cases hz : store_zeros m₁ bnew 0
                  (init_data_list_size v.gvar_init) with
              | none => simp [hz] at halloc
              | some m₂ =>
                  cases hi : store_init_data_list symGe bnew m₂ 0 v.gvar_init with
                  | none => simp [hz, hi] at halloc
                  | some m₃ =>
                      have hdrop : Mem.drop_perm m₃ bnew 0
                          (init_data_list_size v.gvar_init) (perm_globvar v) =
                          some m' := by
                        simpa [hz, hi] using halloc
                      have hbnew : g.genv_next = bnew :=
                        hnext.trans (Mem.alloc_result m 0
                          (init_data_list_size v.gvar_init) m₁ bnew ha).symm
                      rw [hbnew]
                      refine ⟨?_, ?_, ?_, ?_⟩
                      · intro ofs hofs
                        exact Mem.perm_drop_1 m₃ bnew 0
                          (init_data_list_size v.gvar_init) (perm_globvar v) m'
                          hdrop ofs .Cur hofs
                      · intro ofs k p hperm
                        have hperm₃ := Mem.perm_drop_4 m₃ bnew 0
                          (init_data_list_size v.gvar_init) (perm_globvar v) m'
                          hdrop bnew ofs k p hperm
                        have hperm₂ := (store_init_data_list_perm symGe hi).mpr hperm₃
                        have hperm₁ := (store_zeros_perm hz).mpr hperm₂
                        have hrange := Mem.perm_alloc_3 m 0
                          (init_data_list_size v.gvar_init) m₁ bnew ha
                          ofs k p hperm₁
                        exact ⟨hrange.1, hrange.2,
                          Mem.perm_drop_2 m₃ bnew 0
                            (init_data_list_size v.gvar_init) (perm_globvar v)
                            m' hdrop ofs k p hrange hperm⟩
                      · intro hvol
                        have hpread : perm_order (perm_globvar v) .Readable := by
                          cases hr : v.gvar_readonly
                          · simpa [perm_globvar, hvol, hr] using
                              perm_order.perm_W_R
                          · simpa [perm_globvar, hvol, hr] using
                              perm_order.perm_refl Permission.Readable
                        apply load_store_init_data_invariant symGe
                          (m := m₃) (m' := m') (b := bnew)
                        · intro chunk ofs
                          exact Mem.load_drop m₃ bnew 0
                            (init_data_list_size v.gvar_init) (perm_globvar v)
                            m' hdrop chunk bnew ofs (Or.inr (Or.inr (Or.inr hpread)))
                        · exact store_init_data_list_charact symGe hi
                            (store_zeros_read_as_zero hz)
                      · intro hvol
                        have hpread : perm_order (perm_globvar v) .Readable := by
                          cases hr : v.gvar_readonly
                          · simpa [perm_globvar, hvol, hr] using
                              perm_order.perm_W_R
                          · simpa [perm_globvar, hvol, hr] using
                              perm_order.perm_refl Permission.Readable
                        rw [Mem.loadbytes_drop m₃ bnew 0
                          (init_data_list_size v.gvar_init) (perm_globvar v) m'
                          hdrop bnew 0 (init_data_list_size v.gvar_init)
                          (Or.inr (Or.inr (Or.inr hpread)))]
                        exact store_init_data_list_loadbytes symGe hi
                          (store_zeros_loadbytes hz)
    · rw [if_neg hb] at hfind
      have hv : Mem.valid_block m b := by
        unfold Mem.valid_block
        rw [← hnext]
        exact g.genv_defs_range hfind
      have hu := alloc_global_unchanged symGe (fun _ _ => True) halloc
      specialize hinit b gd' hfind
      cases gd' with
      | Gfun f =>
          obtain ⟨hperm, hall⟩ := hinit
          constructor
          · exact Mem.perm_unchanged_on hu trivial hperm
          · intro ofs k p hp
            exact hall ofs k p
              (Mem.perm_unchanged_on_2 hu trivial hv hp)
      | Gvar v =>
          obtain ⟨hrange, hall, hloads, hbytes⟩ := hinit
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro ofs hofs
            exact Mem.perm_unchanged_on hu trivial (hrange ofs hofs)
          · intro ofs k p hp
            exact hall ofs k p (Mem.perm_unchanged_on_2 hu trivial hv hp)
          · intro hvol
            apply load_store_init_data_invariant symGe
              (m := m) (m' := m') (b := b)
            · intro chunk ofs
              exact Mem.load_unchanged_on_1 hu hv (fun _ _ _ => trivial)
            · exact hloads hvol
          · intro hvol
            apply loadbytes_unchanged_on_forward (hbytes hvol) hu
            intro _ _ _
            trivial
  · change g.genv_next.succ = m'.nextblock
    rw [alloc_global_nextblock symGe halloc, hnext]

/-- `Globalenvs.alloc_globals_initialized`: iterating lockstep allocation over
    a definition list preserves the full global initialization invariant. -/
theorem alloc_globals_initialized (symGe g : T F V)
    {gl : List (Ident × Globdef F V)} {m m' : Mem}
    (h : alloc_globals symGe m gl = some m')
    (hnext : g.genv_next = m.nextblock)
    (hinit : globals_initialized symGe g m) :
    globals_initialized symGe (add_globals g gl) m' := by
  induction gl generalizing g m with
  | nil =>
      simp only [alloc_globals] at h
      cases h
      exact hinit
  | cons idg gl ih =>
      obtain ⟨id, gd⟩ := idg
      simp only [alloc_globals] at h
      cases ha : alloc_global symGe m (id, gd) with
      | none => simp [ha] at h
      | some m₁ =>
          have htail : alloc_globals symGe m₁ gl = some m' := by
            simpa [ha] using h
          obtain ⟨hinit₁, hnext₁⟩ :=
            alloc_global_initialized symGe g hnext ha hinit
          simpa only [add_globals, List.foldl_cons] using
            ih (g := add_global g (id, gd)) (m := m₁)
              htail hnext₁ hinit₁

/-! ### Initial memory of a program -/

/-- Allocate and initialize all definitions of a program in an empty memory. -/
def init_mem (p : Program F V) : Option Mem :=
  alloc_globals (globalenv p) Mem.empty p.prog_defs

/-- Successful initialization advances memory and environment in lockstep. -/
theorem init_mem_genv_next (p : Program F V) {m : Mem}
    (h : init_mem p = some m) : (globalenv p).genv_next = m.nextblock := by
  have hm := alloc_globals_nextblock (globalenv p) h
  rw [Mem.nextblock_empty] at hm
  have hg := genv_next_add_globals p.prog_defs (empty_genv p.prog_public)
  exact hg.trans hm.symm

/-- `Globalenvs.init_mem_characterization_gen`: successful program
    initialization establishes the full permission/content invariant for the
    final global environment. -/
theorem init_mem_characterization_gen (p : Program F V) {m : Mem}
    (hinit : init_mem p = some m) :
    globals_initialized (globalenv p) (globalenv p) m := by
  have hbuild : alloc_globals (globalenv p) Mem.empty p.prog_defs = some m := by
    exact hinit
  have hempty : globals_initialized (globalenv p)
      (empty_genv p.prog_public) Mem.empty := by
    intro b gd hfind
    simp [find_def, empty_genv] at hfind
  have hnext : (empty_genv p.prog_public : T F V).genv_next =
      Mem.empty.nextblock := by
    rfl
  simpa only [globalenv] using
    (alloc_globals_initialized (globalenv p) (empty_genv p.prog_public)
      hbuild hnext hempty)

/-- `Globalenvs.init_mem_characterization`: exact permissions and initialized
    contents of a global variable in a successfully built initial memory. -/
theorem init_mem_characterization (p : Program F V) {b : Block}
    {v : Globvar V} {m : Mem}
    (hfind : find_var_info (globalenv p) b = some v)
    (hinit : init_mem p = some m) :
    Mem.range_perm m b 0 (init_data_list_size v.gvar_init) .Cur
        (perm_globvar v) ∧
    (∀ ofs k prm, Mem.perm m b ofs k prm →
      0 ≤ ofs ∧ ofs < init_data_list_size v.gvar_init ∧
        perm_order (perm_globvar v) prm) ∧
    (v.gvar_volatile = false →
      load_store_init_data (globalenv p) m b 0 v.gvar_init) ∧
    (v.gvar_volatile = false →
      Mem.loadbytes m b 0 (init_data_list_size v.gvar_init) =
        some (bytes_of_init_data_list (globalenv p) v.gvar_init)) := by
  exact globals_initialized_variable (init_mem_characterization_gen p hinit) hfind

/-- `Globalenvs.init_mem_characterization_2`: exact permissions of a global
    function block in a successfully built initial memory. -/
theorem init_mem_characterization_2 (p : Program F V) {b : Block}
    {f : F} {m : Mem} (hfind : find_funct_ptr (globalenv p) b = some f)
    (hinit : init_mem p = some m) :
    Mem.perm m b 0 .Cur .Nonempty ∧
      ∀ ofs k prm, Mem.perm m b ofs k prm → ofs = 0 ∧ prm = .Nonempty := by
  exact globals_initialized_function (init_mem_characterization_gen p hinit) hfind

/-- A resolved global symbol denotes a valid block of the initial memory. -/
theorem find_symbol_not_fresh (p : Program F V) {id : Ident} {b : Block}
    {m : Mem} (hinit : init_mem p = some m)
    (hfind : find_symbol (globalenv p) id = some b) : Mem.valid_block m b := by
  unfold Mem.valid_block
  rw [← init_mem_genv_next p hinit]
  exact (globalenv p).genv_symb_range hfind

/-- A resolved global definition denotes a valid block of the initial memory. -/
theorem find_def_not_fresh (p : Program F V) {b : Block} {g : Globdef F V}
    {m : Mem} (hinit : init_mem p = some m)
    (hfind : find_def (globalenv p) b = some g) : Mem.valid_block m b := by
  unfold Mem.valid_block
  rw [← init_mem_genv_next p hinit]
  exact (globalenv p).genv_defs_range hfind

theorem find_funct_ptr_not_fresh (p : Program F V) {b : Block} {f : F}
    {m : Mem} (hinit : init_mem p = some m)
    (hfind : find_funct_ptr (globalenv p) b = some f) : Mem.valid_block m b :=
  find_def_not_fresh p hinit (find_funct_ptr_iff.mp hfind)

theorem find_var_info_not_fresh (p : Program F V) {b : Block} {v : Globvar V}
    {m : Mem} (hinit : init_mem p = some m)
    (hfind : find_var_info (globalenv p) b = some v) : Mem.valid_block m b :=
  find_def_not_fresh p hinit (find_var_info_iff.mp hfind)

/-! ### Initial-memory block characterization -/

/-- A block is valid in a successfully constructed initial memory exactly
    when it lies below the global environment's next fresh block.  This is the
    full block-domain characterization underlying CompCert's
    `init_mem_genv_next` and freshness lemmas. -/
theorem init_mem_valid_block_iff (p : Program F V) {m : Mem}
    (hinit : init_mem p = some m) (b : Block) :
    Mem.valid_block m b ↔ Pos.lt b (globalenv p).genv_next := by
  unfold Mem.valid_block
  rw [init_mem_genv_next p hinit]

/-- Dually, freshness in the initial memory is exactly being at or above the
    symbol environment's next block. -/
theorem init_mem_fresh_block_iff (p : Program F V) {m : Mem}
    (hinit : init_mem p = some m) (b : Block) :
    ¬Mem.valid_block m b ↔ ¬Pos.lt b (globalenv p).genv_next := by
  rw [init_mem_valid_block_iff p hinit]

/-- No symbol can resolve to a block fresh in the initial memory. -/
theorem find_symbol_fresh_none (p : Program F V) {m : Mem}
    (hinit : init_mem p = some m) {b : Block}
    (hfresh : ¬Mem.valid_block m b) (id : Ident) :
    find_symbol (globalenv p) id ≠ some b := by
  intro hfind
  exact hfresh (find_symbol_not_fresh p hinit hfind)

/-- No global definition is installed at a block fresh in the initial
    memory. -/
theorem find_def_fresh_none (p : Program F V) {m : Mem}
    (hinit : init_mem p = some m) {b : Block}
    (hfresh : ¬Mem.valid_block m b) (g : Globdef F V) :
    find_def (globalenv p) b ≠ some g := by
  intro hfind
  exact hfresh (find_def_not_fresh p hinit hfind)

/-- Function lookup fails at every fresh block. -/
theorem find_funct_ptr_fresh_none (p : Program F V) {m : Mem}
    (hinit : init_mem p = some m) {b : Block}
    (hfresh : ¬Mem.valid_block m b) (f : F) :
    find_funct_ptr (globalenv p) b ≠ some f := by
  intro hfind
  exact hfresh (find_funct_ptr_not_fresh p hinit hfind)

/-- Variable lookup fails at every fresh block. -/
theorem find_var_info_fresh_none (p : Program F V) {m : Mem}
    (hinit : init_mem p = some m) {b : Block}
    (hfresh : ¬Mem.valid_block m b) (v : Globvar V) :
    find_var_info (globalenv p) b ≠ some v := by
  intro hfind
  exact hfresh (find_var_info_not_fresh p hinit hfind)

/-- Initial-memory construction is deterministic. -/
theorem init_mem_determ (p : Program F V) {m₁ m₂ : Mem}
    (h₁ : init_mem p = some m₁) (h₂ : init_mem p = some m₂) : m₁ = m₂ := by
  rw [h₁] at h₂
  exact Option.some.inj h₂

/-- Once initialization succeeds, its result is the unique memory satisfying
    the defining computation. -/
theorem init_mem_exists_unique (p : Program F V) {m : Mem}
    (hinit : init_mem p = some m) :
    ∃ m', init_mem p = some m' ∧ ∀ m'', init_mem p = some m'' → m'' = m' := by
  refine ⟨m, hinit, ?_⟩
  intro m' hm'
  exact init_mem_determ p hm' hinit

/-! ### Compatibility with neutral memory injections -/

private theorem store_zeros_loop_neutral {thr : Block} {m m' : Mem}
    {b : Block} {p : Int} {n : Nat}
    (hneut : Mem.inject_neutral thr m) (hb : Pos.lt b thr)
    (h : store_zeros_loop m b p n = some m') :
    Mem.inject_neutral thr m' := by
  induction n generalizing m p with
  | zero =>
      simp only [store_zeros_loop] at h
      cases h
      exact hneut
  | succ n ih =>
      simp only [store_zeros_loop] at h
      cases hs : Mem.store .Mint8unsigned m b p Vzero with
      | none => simp [hs] at h
      | some m₁ =>
          simp only [hs] at h
          apply ih (m := m₁) (p := p + 1)
          · exact Mem.store_inject_neutral hs hneut hb (.inject_int _)
          · exact h

/-- `Globalenvs.store_zeros_neutral`. -/
theorem store_zeros_neutral {thr : Block} {m m' : Mem} {b : Block}
    {p n : Int} (hneut : Mem.inject_neutral thr m) (hb : Pos.lt b thr)
    (h : store_zeros m b p n = some m') : Mem.inject_neutral thr m' := by
  unfold store_zeros at h
  exact store_zeros_loop_neutral hneut hb h

/-- `Globalenvs.store_init_data_neutral`: storing one initializer preserves
    the identity injection below `thr` when all referenced symbols are below
    that threshold. -/
theorem store_init_data_neutral (ge : T F V) {thr : Block}
    (hsym : ∀ id b, find_symbol ge id = some b → Pos.lt b thr)
    {m m' : Mem} {b : Block} {p : Int} {i : InitData}
    (hneut : Mem.inject_neutral thr m) (hb : Pos.lt b thr)
    (h : store_init_data ge m b p i = some m') :
    Mem.inject_neutral thr m' := by
  cases i with
  | Init_int8 n =>
      exact Mem.store_inject_neutral h hneut hb (.inject_int _)
  | Init_int16 n =>
      exact Mem.store_inject_neutral h hneut hb (.inject_int _)
  | Init_int32 n =>
      exact Mem.store_inject_neutral h hneut hb (.inject_int _)
  | Init_int64 n =>
      exact Mem.store_inject_neutral h hneut hb (.inject_long _)
  | Init_float32 n =>
      exact Mem.store_inject_neutral h hneut hb (.inject_single _)
  | Init_float64 n =>
      exact Mem.store_inject_neutral h hneut hb (.inject_float _)
  | Init_space n =>
      simp only [store_init_data] at h
      cases h
      exact hneut
  | Init_addrof id ofs =>
      simp only [store_init_data] at h
      cases hf : find_symbol ge id with
      | none => simp [hf] at h
      | some b' =>
          simp only [hf] at h
          have hb' := hsym id b' hf
          have hflat : Mem.flat_inj thr b' = some (b', 0) := by
            simp [Mem.flat_inj, hb']
          apply Mem.store_inject_neutral h hneut hb
          exact .inject_ptr b' ofs b' ofs 0 hflat (POfs.add_zero ofs).symm

/-- `Globalenvs.store_init_data_list_neutral`. -/
theorem store_init_data_list_neutral (ge : T F V) {thr : Block}
    (hsym : ∀ id b, find_symbol ge id = some b → Pos.lt b thr)
    {il : List InitData} {m m' : Mem} {b : Block} {p : Int}
    (hneut : Mem.inject_neutral thr m) (hb : Pos.lt b thr)
    (h : store_init_data_list ge b m p il = some m') :
    Mem.inject_neutral thr m' := by
  induction il generalizing m p with
  | nil =>
      simp only [store_init_data_list] at h
      cases h
      exact hneut
  | cons i il ih =>
      simp only [store_init_data_list] at h
      cases hi : store_init_data ge m b p i with
      | none => simp [hi] at h
      | some m₁ =>
          simp only [hi] at h
          exact ih (store_init_data_neutral ge hsym hneut hb hi) h

/-- `Globalenvs.alloc_global_neutral`: allocating and initializing one global
    preserves the flat identity injection below `thr`. -/
theorem alloc_global_neutral (ge : T F V) {thr : Block}
    (hsym : ∀ id b, find_symbol ge id = some b → Pos.lt b thr)
    {g : Ident × Globdef F V} {m m' : Mem}
    (h : alloc_global ge m g = some m')
    (hneut : Mem.inject_neutral thr m)
    (hnext : Pos.lt m.nextblock thr) :
    Mem.inject_neutral thr m' := by
  obtain ⟨id, gd⟩ := g
  cases gd with
  | Gfun f =>
      simp only [alloc_global] at h
      cases ha : Mem.alloc m 0 1 with
      | mk m₁ b =>
          simp only [ha] at h
          have hb : Pos.lt b thr := by
            rw [Mem.alloc_result m 0 1 m₁ b ha]
            exact hnext
          apply Mem.drop_inject_neutral h _ hb
          exact Mem.alloc_inject_neutral ha hneut hnext
  | Gvar v =>
      simp only [alloc_global] at h
      cases ha : Mem.alloc m 0 (init_data_list_size v.gvar_init) with
      | mk m₁ b =>
          simp only [ha] at h
          cases hz : store_zeros m₁ b 0 (init_data_list_size v.gvar_init) with
          | none => simp [hz] at h
          | some m₂ =>
              simp only [hz] at h
              cases hi : store_init_data_list ge b m₂ 0 v.gvar_init with
              | none => simp [hi] at h
              | some m₃ =>
                  change (store_init_data_list ge b m₂ 0 v.gvar_init).bind
                    (fun m₃ => Mem.drop_perm m₃ b 0
                      (init_data_list_size v.gvar_init) (perm_globvar v)) =
                    some m' at h
                  rw [hi] at h
                  simp only [Option.bind_some] at h
                  have hb : Pos.lt b thr := by
                    rw [Mem.alloc_result m 0
                      (init_data_list_size v.gvar_init) m₁ b ha]
                    exact hnext
                  apply Mem.drop_inject_neutral h _ hb
                  apply store_init_data_list_neutral ge hsym _ hb hi
                  apply store_zeros_neutral _ hb hz
                  exact Mem.alloc_inject_neutral ha hneut hnext

/-- `Globalenvs.alloc_globals_neutral`: allocating a sequence of globals
    preserves neutral injection whenever the final fresh block remains below
    the threshold. -/
theorem alloc_globals_neutral (ge : T F V) {thr : Block}
    (hsym : ∀ id b, find_symbol ge id = some b → Pos.lt b thr)
    {gl : List (Ident × Globdef F V)} {m m' : Mem}
    (h : alloc_globals ge m gl = some m')
    (hneut : Mem.inject_neutral thr m)
    (hfinal : Pos.le m'.nextblock thr) :
    Mem.inject_neutral thr m' := by
  induction gl generalizing m with
  | nil =>
      simp only [alloc_globals] at h
      cases h
      exact hneut
  | cons g gl ih =>
      simp only [alloc_globals] at h
      cases hg : alloc_global ge m g with
      | none => simp [hg] at h
      | some m₁ =>
          simp only [hg] at h
          have hadvance : Pos.le m₁.nextblock m'.nextblock := by
            rw [alloc_globals_nextblock ge h]
            simpa only [advance_next] using advance_next_le gl m₁.nextblock
          have hhead := alloc_global_nextblock ge hg
          have hnext : Pos.lt m.nextblock thr := by
            change m₁.nextblock.toNat ≤ m'.nextblock.toNat at hadvance
            change m'.nextblock.toNat ≤ thr.toNat at hfinal
            change m.nextblock.toNat < thr.toNat
            rw [hhead, Pos.toNat_succ] at hadvance
            omega
          exact ih h
            (alloc_global_neutral ge hsym hg hneut hnext)

/-- `Globalenvs.initmem_inject`: a successfully constructed initial memory
    injects into itself through the flat injection over all valid blocks. -/
theorem initmem_inject (p : Program F V) {m : Mem}
    (hinit : init_mem p = some m) :
    Mem.inject (Mem.flat_inj m.nextblock) m m := by
  apply Mem.neutral_inject m
  apply alloc_globals_neutral (globalenv p) (thr := m.nextblock) _ hinit
  · exact Mem.empty_inject_neutral m.nextblock
  · exact Pos.le_refl m.nextblock
  · intro id b hfind
    exact find_symbol_not_fresh p hinit hfind

/-! ### Alignment and symbol-existence inversion -/

/-- `Globalenvs.init_data_alignment`. -/
def init_data_alignment : InitData → Int
  | .Init_int8 _ => 1
  | .Init_int16 _ => 2
  | .Init_int32 _ => 4
  | .Init_int64 _ => Archi.align_int64
  | .Init_float32 _ => 4
  | .Init_float64 _ => Archi.align_float64
  | .Init_addrof _ _ => if Archi.ptr64 then 8 else 4
  | .Init_space _ => 1

/-- `Globalenvs.init_data_list_aligned`. -/
def init_data_list_aligned : Int → List InitData → Prop
  | _, [] => True
  | p, i :: il => init_data_alignment i ∣ p ∧
      init_data_list_aligned (p + init_data_size i) il

/-- `Globalenvs.store_init_data_aligned`: every successful initializer store
    witnesses the alignment required by that initializer. -/
theorem store_init_data_aligned (ge : T F V) {m m' : Mem} {b : Block}
    {p : Int} {i : InitData} (h : store_init_data ge m b p i = some m') :
    init_data_alignment i ∣ p := by
  cases i with
  | Init_space n => exact Int.one_dvd p
  | Init_addrof id ofs =>
      simp only [store_init_data] at h
      cases hf : find_symbol ge id with
      | none => simp [hf] at h
      | some b' =>
          simp only [hf] at h
          simpa [init_data_alignment, align_chunk_Mptr, Archi.ptr64] using
            (Mem.store_valid_access_3 Mptr m b p (.Vptr b' ofs) m' h).2
  | Init_int8 n =>
      exact (Mem.store_valid_access_3 .Mint8unsigned m b p (.Vint n) m' h).2
  | Init_int16 n =>
      simpa [init_data_alignment, align_chunk] using
        (Mem.store_valid_access_3 .Mint16unsigned m b p (.Vint n) m' h).2
  | Init_int32 n =>
      simpa [init_data_alignment, align_chunk] using
        (Mem.store_valid_access_3 .Mint32 m b p (.Vint n) m' h).2
  | Init_int64 n =>
      simpa [init_data_alignment, align_chunk] using
        (Mem.store_valid_access_3 .Mint64 m b p (.Vlong n) m' h).2
  | Init_float32 n =>
      simpa [init_data_alignment, align_chunk] using
        (Mem.store_valid_access_3 .Mfloat32 m b p (.Vsingle n) m' h).2
  | Init_float64 n =>
      simpa [init_data_alignment, align_chunk] using
        (Mem.store_valid_access_3 .Mfloat64 m b p (.Vfloat n) m' h).2

/-- `Globalenvs.store_init_data_list_aligned`. -/
theorem store_init_data_list_aligned (ge : T F V)
    {il : List InitData} {m m' : Mem} {b : Block} {p : Int}
    (h : store_init_data_list ge b m p il = some m') :
    init_data_list_aligned p il := by
  induction il generalizing m p with
  | nil => trivial
  | cons i il ih =>
      simp only [store_init_data_list] at h
      cases hi : store_init_data ge m b p i with
      | none => simp [hi] at h
      | some m₁ =>
          simp only [hi] at h
          exact ⟨store_init_data_aligned ge hi, ih h⟩

/-- `Globalenvs.store_init_data_list_free_idents`: every address initializer
    in a successfully stored list resolves to a symbol block. -/
theorem store_init_data_list_free_idents (ge : T F V)
    {il : List InitData} {m m' : Mem} {b : Block} {p : Int}
    {id : Ident} {ofs : Ptrofs}
    (h : store_init_data_list ge b m p il = some m')
    (hmem : InitData.Init_addrof id ofs ∈ il) :
    ∃ b', find_symbol ge id = some b' := by
  induction il generalizing m p with
  | nil => simp at hmem
  | cons i il ih =>
      simp only [store_init_data_list] at h
      cases hi : store_init_data ge m b p i with
      | none => simp [hi] at h
      | some m₁ =>
          simp only [hi] at h
          rcases List.mem_cons.mp hmem with heq | htail
          · subst i
            simp only [store_init_data] at hi
            cases hf : find_symbol ge id with
            | none => simp [hf] at hi
            | some b' => exact ⟨b', rfl⟩
          · exact ih h htail

/-- `Globalenvs.init_mem_inversion`: successful initial-memory construction
    implies alignment of every variable initializer and resolution of every
    address initializer it contains. -/
theorem init_mem_inversion (p : Program F V) {m : Mem} {id : Ident}
    {v : Globvar V} (hinit : init_mem p = some m)
    (hmem : (id, Globdef.Gvar v) ∈ p.prog_defs) :
    init_data_list_aligned 0 v.gvar_init ∧
      ∀ sym ofs, InitData.Init_addrof sym ofs ∈ v.gvar_init →
        ∃ b, find_symbol (globalenv p) sym = some b := by
  have aux : ∀ (defs : List (Ident × Globdef F V)) (m₀ m' : Mem),
      alloc_globals (globalenv p) m₀ defs = some m' →
      (id, Globdef.Gvar v) ∈ defs →
      init_data_list_aligned 0 v.gvar_init ∧
        ∀ sym ofs, InitData.Init_addrof sym ofs ∈ v.gvar_init →
          ∃ b, find_symbol (globalenv p) sym = some b := by
    intro defs
    induction defs with
    | nil => intro m₀ m' _ h; simp at h
    | cons idg defs ih =>
        intro m₀ m' halloc hin
        simp only [alloc_globals] at halloc
        cases ha : alloc_global (globalenv p) m₀ idg with
        | none => simp [ha] at halloc
        | some m₁ =>
            simp only [ha] at halloc
            rcases List.mem_cons.mp hin with heq | htail
            · cases heq
              simp only [alloc_global] at ha
              cases hm : Mem.alloc m₀ 0 (init_data_list_size v.gvar_init) with
              | mk m₂ b =>
                  simp only [hm] at ha
                  cases hz : store_zeros m₂ b 0
                      (init_data_list_size v.gvar_init) with
                  | none => simp [hz] at ha
                  | some m₃ =>
                      cases hs : store_init_data_list (globalenv p) b m₃ 0
                          v.gvar_init with
                      | none => simp [hz, hs] at ha
                      | some m₄ =>
                          refine ⟨store_init_data_list_aligned (globalenv p) hs,
                            ?_⟩
                          intro sym ofs haddr
                          exact store_init_data_list_free_idents
                            (globalenv p) hs haddr
            · exact ih m₁ m' halloc htail
  exact aux p.prog_defs Mem.empty m hinit hmem

/-! ### Existence of initial-memory construction -/

private theorem store_zeros_loop_exists {m : Mem} {b : Block} {p : Int}
    {n : Nat}
    (hrange : Mem.range_perm m b p (p + (n : Int)) .Cur .Writable) :
    ∃ m', store_zeros_loop m b p n = some m' := by
  induction n generalizing m p with
  | zero => exact ⟨m, rfl⟩
  | succ n ih =>
      have hva : Mem.valid_access m .Mint8unsigned b p .Writable := by
        constructor
        · intro q hq
          apply hrange q
          simp only [size_chunk] at hq
          push_cast
          omega
        · exact Int.one_dvd p
      obtain ⟨m₁, hs⟩ := Mem.valid_access_store m .Mint8unsigned b p Vzero hva
      have htail : Mem.range_perm m₁ b (p + 1)
          (p + 1 + (n : Int)) .Cur .Writable := by
        intro q hq
        apply Mem.perm_store_1 .Mint8unsigned m b p Vzero m₁ hs
        apply hrange q
        push_cast
        omega
      obtain ⟨m', ht⟩ := ih htail
      exact ⟨m', by simp [store_zeros_loop, hs, ht]⟩

/-- `Globalenvs.store_zeros_exists`. -/
theorem store_zeros_exists {m : Mem} {b : Block} {p n : Int}
    (hrange : Mem.range_perm m b p (p + n) .Cur .Writable) :
    ∃ m', store_zeros m b p n = some m' := by
  by_cases hn : 0 ≤ n
  · have hrange' : Mem.range_perm m b p (p + (n.toNat : Int))
        .Cur .Writable := by
      simpa [Int.toNat_of_nonneg hn] using hrange
    obtain ⟨m', h⟩ := store_zeros_loop_exists hrange'
    exact ⟨m', h⟩
  · have hn0 : n.toNat = 0 := Int.toNat_eq_zero.mpr (by omega)
    exact ⟨m, by simp [store_zeros, hn0, store_zeros_loop]⟩

/-- `Globalenvs.store_init_data_exists`. -/
theorem store_init_data_exists (ge : T F V) {m : Mem} {b : Block}
    {p : Int} {i : InitData}
    (hrange : Mem.range_perm m b p (p + init_data_size i) .Cur .Writable)
    (halign : init_data_alignment i ∣ p)
    (hresolve : ∀ id ofs, i = .Init_addrof id ofs →
      ∃ b', find_symbol ge id = some b') :
    ∃ m', store_init_data ge m b p i = some m' := by
  have store_exists (chunk : MemoryChunk) (v : Val)
      (hsize : init_data_size i = size_chunk chunk)
      (ha : init_data_alignment i = align_chunk chunk) :
      ∃ m', Mem.store chunk m b p v = some m' := by
    apply Mem.valid_access_store
    constructor
    · intro q hq
      apply hrange q
      rw [hsize]
      exact hq
    · rw [← ha]
      exact halign
  cases i with
  | Init_int8 n =>
      exact store_exists .Mint8unsigned (.Vint n) (by rfl) (by rfl)
  | Init_int16 n =>
      exact store_exists .Mint16unsigned (.Vint n) (by rfl) (by rfl)
  | Init_int32 n =>
      exact store_exists .Mint32 (.Vint n) (by rfl) (by rfl)
  | Init_int64 n =>
      exact store_exists .Mint64 (.Vlong n) (by rfl) (by rfl)
  | Init_float32 n =>
      exact store_exists .Mfloat32 (.Vsingle n) (by rfl) (by rfl)
  | Init_float64 n =>
      exact store_exists .Mfloat64 (.Vfloat n) (by rfl) (by rfl)
  | Init_space n => exact ⟨m, rfl⟩
  | Init_addrof id ofs =>
      obtain ⟨b', hfind⟩ := hresolve id ofs rfl
      obtain ⟨m', hs⟩ := store_exists Mptr (.Vptr b' ofs)
        (by simp [init_data_size, size_chunk_Mptr, Archi.ptr64])
        (by simp [init_data_alignment, align_chunk_Mptr, Archi.ptr64])
      exact ⟨m', by simp [store_init_data, hfind, hs]⟩

/-- `Globalenvs.store_init_data_list_exists`. -/
theorem store_init_data_list_exists (ge : T F V)
    {il : List InitData} {m : Mem} {b : Block} {p : Int}
    (hrange : Mem.range_perm m b p (p + init_data_list_size il)
      .Cur .Writable)
    (halign : init_data_list_aligned p il)
    (hresolve : ∀ id ofs, InitData.Init_addrof id ofs ∈ il →
      ∃ b', find_symbol ge id = some b') :
    ∃ m', store_init_data_list ge b m p il = some m' := by
  induction il generalizing m p with
  | nil => exact ⟨m, rfl⟩
  | cons i il ih =>
      change init_data_alignment i ∣ p ∧
        init_data_list_aligned (p + init_data_size i) il at halign
      have hsize_i := init_data_size_pos i
      have hsize_il := init_data_list_size_pos il
      have hhead : Mem.range_perm m b p (p + init_data_size i)
          .Cur .Writable := by
        intro q hq
        apply hrange q
        simp only [init_data_list_size]
        omega
      have hresolve_head : ∀ id ofs, i = .Init_addrof id ofs →
          ∃ b', find_symbol ge id = some b' := by
        intro id ofs heq
        subst i
        exact hresolve id ofs (List.Mem.head _)
      obtain ⟨m₁, hi⟩ :=
        store_init_data_exists ge hhead halign.1 hresolve_head
      have htail : Mem.range_perm m₁ b (p + init_data_size i)
          (p + init_data_size i + init_data_list_size il) .Cur .Writable := by
        intro q hq
        apply (store_init_data_perm ge hi).mp
        apply hrange q
        simp only [init_data_list_size]
        omega
      have hresolve_tail : ∀ id ofs, InitData.Init_addrof id ofs ∈ il →
          ∃ b', find_symbol ge id = some b' := by
        intro id ofs hmem
        exact hresolve id ofs (List.mem_cons_of_mem _ hmem)
      obtain ⟨m', ht⟩ := ih htail halign.2 hresolve_tail
      exact ⟨m', by simp [store_init_data_list, hi, ht]⟩

/-- `Globalenvs.alloc_global_exists`: alignment and symbol resolution are
    sufficient for allocation of one global definition to succeed. -/
theorem alloc_global_exists (ge : T F V) (m : Mem)
    (g : Ident × Globdef F V)
    (hcond : match g.2 with
      | .Gfun _ => True
      | .Gvar v => init_data_list_aligned 0 v.gvar_init ∧
          ∀ id ofs, InitData.Init_addrof id ofs ∈ v.gvar_init →
            ∃ b, find_symbol ge id = some b) :
    ∃ m', alloc_global ge m g = some m' := by
  obtain ⟨id, gd⟩ := g
  cases gd with
  | Gfun f =>
      cases ha : Mem.alloc m 0 1 with
      | mk m₁ b =>
          have hrange : Mem.range_perm m₁ b 0 1 .Cur .Freeable := by
            intro q hq
            exact Mem.perm_alloc_2 m 0 1 m₁ b ha q .Cur hq
          obtain ⟨m', hdrop⟩ :=
            Mem.range_perm_drop_2 m₁ b 0 1 .Nonempty hrange
          exact ⟨m', by simp [alloc_global, ha, hdrop]⟩
  | Gvar v =>
      obtain ⟨halign, hresolve⟩ := hcond
      cases ha : Mem.alloc m 0 (init_data_list_size v.gvar_init) with
      | mk m₁ b =>
          have hfree₁ : Mem.range_perm m₁ b 0
              (init_data_list_size v.gvar_init) .Cur .Freeable := by
            intro q hq
            exact Mem.perm_alloc_2 m 0 (init_data_list_size v.gvar_init)
              m₁ b ha q .Cur hq
          have hwrite₁ : Mem.range_perm m₁ b 0
              (init_data_list_size v.gvar_init) .Cur .Writable := by
            intro q hq
            exact Mem.perm_implies m₁ b q .Cur .Freeable .Writable
              (hfree₁ q hq) (.perm_F_any _)
          obtain ⟨m₂, hz⟩ := store_zeros_exists
            (m := m₁) (b := b) (p := 0)
            (n := init_data_list_size v.gvar_init) (by simpa using hwrite₁)
          have hfree₂ : Mem.range_perm m₂ b 0
              (init_data_list_size v.gvar_init) .Cur .Freeable := by
            intro q hq
            exact (store_zeros_perm hz).mp (hfree₁ q hq)
          have hwrite₂ : Mem.range_perm m₂ b 0
              (init_data_list_size v.gvar_init) .Cur .Writable := by
            intro q hq
            exact Mem.perm_implies m₂ b q .Cur .Freeable .Writable
              (hfree₂ q hq) (.perm_F_any _)
          obtain ⟨m₃, hi⟩ := store_init_data_list_exists ge
            (il := v.gvar_init) (m := m₂) (b := b) (p := 0)
            (by simpa using hwrite₂) halign hresolve
          have hfree₃ : Mem.range_perm m₃ b 0
              (init_data_list_size v.gvar_init) .Cur .Freeable := by
            intro q hq
            exact (store_init_data_list_perm ge hi).mp (hfree₂ q hq)
          obtain ⟨m', hdrop⟩ := Mem.range_perm_drop_2 m₃ b 0
            (init_data_list_size v.gvar_init) (perm_globvar v) hfree₃
          exact ⟨m', by simp [alloc_global, ha, hz, hi, hdrop]⟩

/-- `Globalenvs.init_mem_exists`: alignment and symbol resolution for every
    variable are sufficient for the program's initial memory to exist. -/
theorem init_mem_exists (p : Program F V)
    (hall : ∀ id v, (id, Globdef.Gvar v) ∈ p.prog_defs →
      init_data_list_aligned 0 v.gvar_init ∧
        ∀ sym ofs, InitData.Init_addrof sym ofs ∈ v.gvar_init →
          ∃ b, find_symbol (globalenv p) sym = some b) :
    ∃ m, init_mem p = some m := by
  have aux : ∀ (defs : List (Ident × Globdef F V)) (m : Mem),
      (∀ id v, (id, Globdef.Gvar v) ∈ defs →
        init_data_list_aligned 0 v.gvar_init ∧
          ∀ sym ofs, InitData.Init_addrof sym ofs ∈ v.gvar_init →
            ∃ b, find_symbol (globalenv p) sym = some b) →
      ∃ m', alloc_globals (globalenv p) m defs = some m' := by
    intro defs
    induction defs with
    | nil =>
        intro m _
        exact ⟨m, rfl⟩
    | cons idg defs ih =>
        intro m hdefs
        obtain ⟨id, gd⟩ := idg
        have hexists : ∃ m₁, alloc_global (globalenv p) m (id, gd) = some m₁ := by
          cases gd with
          | Gfun f =>
              exact alloc_global_exists (globalenv p) m (id, .Gfun f) trivial
          | Gvar v =>
              exact alloc_global_exists (globalenv p) m (id, .Gvar v)
                (hdefs id v (List.Mem.head _))
        obtain ⟨m₁, ha⟩ := hexists
        have htail : ∀ id v, (id, Globdef.Gvar v) ∈ defs →
            init_data_list_aligned 0 v.gvar_init ∧
              ∀ sym ofs, InitData.Init_addrof sym ofs ∈ v.gvar_init →
                ∃ b, find_symbol (globalenv p) sym = some b := by
          intro id' v hmem
          exact hdefs id' v (List.mem_cons_of_mem _ hmem)
        obtain ⟨m', ht⟩ := ih m₁ htail
        exact ⟨m', by simp [alloc_globals, ha, ht]⟩
  exact aux p.prog_defs Mem.empty hall

/-! ### Commutation of environment construction with related definitions -/

/-- `Globalenvs.match_genvs`: two global environments have identical block
    layout and symbols, while their definitions are pointwise related by `R`. -/
structure match_genvs {F₁ V₁ F₂ V₂ : Type u}
    (R : Globdef F₁ V₁ → Globdef F₂ V₂ → Prop)
    (ge₁ : T F₁ V₁) (ge₂ : T F₂ V₂) : Prop where
  mge_next : ge₂.genv_next = ge₁.genv_next
  mge_symb : ∀ id, PTree.get id ge₂.genv_symb = PTree.get id ge₁.genv_symb
  mge_defs : ∀ b, OptionRel R (PTree.get b ge₁.genv_defs)
    (PTree.get b ge₂.genv_defs)

/-- `Globalenvs.add_global_match`. -/
theorem add_global_match {F₁ V₁ F₂ V₂ : Type u}
    (R : Globdef F₁ V₁ → Globdef F₂ V₂ → Prop)
    {ge₁ : T F₁ V₁} {ge₂ : T F₂ V₂} {id : Ident}
    {g₁ : Globdef F₁ V₁} {g₂ : Globdef F₂ V₂}
    (hm : match_genvs R ge₁ ge₂) (hg : R g₁ g₂) :
    match_genvs R (add_global ge₁ (id, g₁)) (add_global ge₂ (id, g₂)) := by
  constructor
  · simp [add_global, hm.mge_next]
  · intro id'
    change PTree.get id' (PTree.set id ge₂.genv_next ge₂.genv_symb) =
      PTree.get id' (PTree.set id ge₁.genv_next ge₁.genv_symb)
    rw [hm.mge_next, PTree.gsspec, PTree.gsspec]
    split
    · rfl
    · exact hm.mge_symb id'
  · intro b
    change OptionRel R
      (PTree.get b (PTree.set ge₁.genv_next g₁ ge₁.genv_defs))
      (PTree.get b (PTree.set ge₂.genv_next g₂ ge₂.genv_defs))
    rw [hm.mge_next, PTree.gsspec, PTree.gsspec]
    by_cases hb : b = ge₁.genv_next
    · simp only [if_pos hb]
      exact .some hg
    · simp only [if_neg hb]
      exact hm.mge_defs b

/-- `Globalenvs.add_globals_match`. -/
theorem add_globals_match {F₁ V₁ F₂ V₂ : Type u}
    (R : Globdef F₁ V₁ → Globdef F₂ V₂ → Prop)
    {gl₁ : List (Ident × Globdef F₁ V₁)}
    {gl₂ : List (Ident × Globdef F₂ V₂)}
    (hgl : ListForall2 (fun idg₁ idg₂ =>
      idg₁.1 = idg₂.1 ∧ R idg₁.2 idg₂.2) gl₁ gl₂)
    {ge₁ : T F₁ V₁} {ge₂ : T F₂ V₂}
    (hm : match_genvs R ge₁ ge₂) :
    match_genvs R (add_globals ge₁ gl₁) (add_globals ge₂ gl₂) := by
  induction hgl generalizing ge₁ ge₂ with
  | nil => exact hm
  | @cons idg₁ idg₂ gl₁ gl₂ hhead htail ih =>
      obtain ⟨id₁, g₁⟩ := idg₁
      obtain ⟨id₂, g₂⟩ := idg₂
      obtain ⟨hid, hg⟩ := hhead
      change id₁ = id₂ at hid
      change R g₁ g₂ at hg
      subst id₂
      simp only [add_globals, List.foldl_cons]
      exact ih (add_global_match R hm hg)

/-- The definition-lookup projection of `match_genvs`. -/
theorem find_def_match_2 {F₁ V₁ F₂ V₂ : Type u}
    {R : Globdef F₁ V₁ → Globdef F₂ V₂ → Prop}
    {ge₁ : T F₁ V₁} {ge₂ : T F₂ V₂}
    (hm : match_genvs R ge₁ ge₂) (b : Block) :
    OptionRel R (find_def ge₁ b) (find_def ge₂ b) :=
  hm.mge_defs b

/-- A successful source definition lookup has a related target lookup. -/
theorem find_def_match {F₁ V₁ F₂ V₂ : Type u}
    {R : Globdef F₁ V₁ → Globdef F₂ V₂ → Prop}
    {ge₁ : T F₁ V₁} {ge₂ : T F₂ V₂}
    (hm : match_genvs R ge₁ ge₂) {b : Block} {g₁ : Globdef F₁ V₁}
    (hfind : find_def ge₁ b = some g₁) :
    ∃ g₂, find_def ge₂ b = some g₂ ∧ R g₁ g₂ := by
  cases htarget : find_def ge₂ b with
  | none =>
      have hrel := find_def_match_2 hm b
      rw [hfind, htarget] at hrel
      exact nomatch hrel
  | some g₂ =>
      have hrel := find_def_match_2 hm b
      rw [hfind, htarget] at hrel
      cases hrel with
      | some hxy => exact ⟨g₂, rfl, hxy⟩

/-- The symbol-table projection of `match_genvs`. -/
theorem find_symbol_match {F₁ V₁ F₂ V₂ : Type u}
    {R : Globdef F₁ V₁ → Globdef F₂ V₂ → Prop}
    {ge₁ : T F₁ V₁} {ge₂ : T F₂ V₂}
    (hm : match_genvs R ge₁ ge₂) (id : Ident) :
    find_symbol ge₂ id = find_symbol ge₁ id :=
  hm.mge_symb id

/-! ### Environments of related programs -/

/-- `Globalenvs.globalenvs_match`: pointwise-related program definitions
    produce global environments with the same layout and symbols. -/
theorem globalenvs_match {C F₁ V₁ F₂ V₂ : Type u} [Linker C]
    (match_fundef : C → F₁ → F₂ → Prop)
    (match_varinfo : V₁ → V₂ → Prop) (ctx : C)
    (p : Program F₁ V₁) (tp : Program F₂ V₂)
    (hprog : match_program_gen match_fundef match_varinfo ctx p tp) :
    match_genvs (match_globdef match_fundef match_varinfo ctx)
      (globalenv p) (globalenv tp) := by
  unfold globalenv
  apply add_globals_match (match_globdef match_fundef match_varinfo ctx)
  · exact hprog.1
  · constructor
    · rfl
    · intro id
      simp [empty_genv, PTree.gempty]
    · intro b
      change OptionRel _ (PTree.get b (PTree.empty _))
        (PTree.get b (PTree.empty _))
      simp only [PTree.gempty]
      exact .none

/-- `Globalenvs.find_funct_ptr_match`. -/
theorem find_funct_ptr_match {C F₁ V₁ F₂ V₂ : Type u} [Linker C]
    (match_fundef : C → F₁ → F₂ → Prop)
    (match_varinfo : V₁ → V₂ → Prop) (ctx : C)
    {p : Program F₁ V₁} {tp : Program F₂ V₂}
    (hprog : match_program_gen match_fundef match_varinfo ctx p tp)
    {b : Block} {f : F₁}
    (hfind : find_funct_ptr (globalenv p) b = some f) :
    ∃ ctx' tf, find_funct_ptr (globalenv tp) b = some tf ∧
      match_fundef ctx' f tf ∧ linkorder ctx' ctx := by
  have hdef : find_def (globalenv p) b = some (.Gfun f) :=
    find_funct_ptr_iff.mp hfind
  obtain ⟨tg, ht, hmatch⟩ :=
    find_def_match (globalenvs_match match_fundef match_varinfo ctx p tp hprog) hdef
  cases hmatch with
  | fun_def horder hfun =>
      refine ⟨_, _, find_funct_ptr_iff.mpr ht, hfun, horder⟩

/-- `Globalenvs.find_funct_match`. -/
theorem find_funct_match {C F₁ V₁ F₂ V₂ : Type u} [Linker C]
    (match_fundef : C → F₁ → F₂ → Prop)
    (match_varinfo : V₁ → V₂ → Prop) (ctx : C)
    {p : Program F₁ V₁} {tp : Program F₂ V₂}
    (hprog : match_program_gen match_fundef match_varinfo ctx p tp)
    {v : Val} {f : F₁} (hfind : find_funct (globalenv p) v = some f) :
    ∃ ctx' tf, find_funct (globalenv tp) v = some tf ∧
      match_fundef ctx' f tf ∧ linkorder ctx' ctx := by
  obtain ⟨b, rfl⟩ := find_funct_inv hfind
  rw [find_funct_find_funct_ptr] at hfind ⊢
  exact find_funct_ptr_match match_fundef match_varinfo ctx hprog hfind

/-- `Globalenvs.find_var_info_match`. -/
theorem find_var_info_match {C F₁ V₁ F₂ V₂ : Type u} [Linker C]
    (match_fundef : C → F₁ → F₂ → Prop)
    (match_varinfo : V₁ → V₂ → Prop) (ctx : C)
    {p : Program F₁ V₁} {tp : Program F₂ V₂}
    (hprog : match_program_gen match_fundef match_varinfo ctx p tp)
    {b : Block} {v : Globvar V₁}
    (hfind : find_var_info (globalenv p) b = some v) :
    ∃ tv, find_var_info (globalenv tp) b = some tv ∧
      match_globvar match_varinfo v tv := by
  have hdef : find_def (globalenv p) b = some (.Gvar v) :=
    find_var_info_iff.mp hfind
  obtain ⟨tg, ht, hmatch⟩ :=
    find_def_match (globalenvs_match match_fundef match_varinfo ctx p tp hprog) hdef
  cases hmatch with
  | var_def hv => exact ⟨_, find_var_info_iff.mpr ht, hv⟩

/-- `Globalenvs.senv_match`: related programs have observationally
    equivalent symbol environments. -/
theorem senv_match {C F₁ V₁ F₂ V₂ : Type u} [Linker C]
    (match_fundef : C → F₁ → F₂ → Prop)
    (match_varinfo : V₁ → V₂ → Prop) (ctx : C)
    (p : Program F₁ V₁) (tp : Program F₂ V₂)
    (hprog : match_program_gen match_fundef match_varinfo ctx p tp) :
    Senv.equiv (to_senv (globalenv p)) (to_senv (globalenv tp)) := by
  let hm := globalenvs_match match_fundef match_varinfo ctx p tp hprog
  constructor
  · exact hm.mge_symb
  · constructor
    · intro id
      simp only [to_senv, public_symbol]
      rw [show find_symbol (globalenv tp) id =
          find_symbol (globalenv p) id from hm.mge_symb id,
        globalenv_public, globalenv_public, hprog.2.2]
    · intro b
      change block_is_volatile (globalenv tp) b =
        block_is_volatile (globalenv p) b
      cases hs : find_def (globalenv p) b with
      | none =>
          cases ht : find_def (globalenv tp) b with
          | none => simp [block_is_volatile, find_var_info, hs, ht]
          | some tg =>
              have hd := hm.mge_defs b
              change OptionRel _ (find_def (globalenv p) b)
                (find_def (globalenv tp) b) at hd
              rw [hs, ht] at hd
              exact nomatch hd
      | some sg =>
          cases ht : find_def (globalenv tp) b with
          | none =>
              have hd := hm.mge_defs b
              change OptionRel _ (find_def (globalenv p) b)
                (find_def (globalenv tp) b) at hd
              rw [hs, ht] at hd
              exact nomatch hd
          | some tg =>
              have hd := hm.mge_defs b
              change OptionRel _ (find_def (globalenv p) b)
                (find_def (globalenv tp) b) at hd
              rw [hs, ht] at hd
              cases hd with
              | some hgd =>
                  cases hgd with
                  | fun_def horder hfun =>
                      simp [block_is_volatile, find_var_info, hs, ht]
                  | var_def hv =>
                      cases hv
                      simp [block_is_volatile, find_var_info, hs, ht]

/-- Initializer storage is insensitive to the non-symbol portions of a
    global environment. -/
theorem store_init_data_list_eq_of_symbols {F₁ V₁ F₂ V₂ : Type u}
    (ge₁ : T F₁ V₁) (ge₂ : T F₂ V₂)
    (hsym : ∀ id, find_symbol ge₂ id = find_symbol ge₁ id)
    (b : Block) (m : Mem) (p : Int) (il : List InitData) :
    store_init_data_list ge₂ b m p il = store_init_data_list ge₁ b m p il := by
  induction il generalizing m p with
  | nil => rfl
  | cons i il ih =>
      simp only [store_init_data_list]
      have hsingle : store_init_data ge₂ m b p i =
          store_init_data ge₁ m b p i := by
        cases i <;> simp [store_init_data, hsym]
      rw [hsingle]
      cases hs : store_init_data ge₁ m b p i with
      | none => rfl
      | some m₁ => exact ih m₁ (p + init_data_size i)

/-- `Globalenvs.store_init_data_list_match`, in its generic symbol-equivalence
    form. -/
theorem store_init_data_list_match {F₁ V₁ F₂ V₂ : Type u}
    {ge₁ : T F₁ V₁} {ge₂ : T F₂ V₂}
    (hsym : ∀ id, find_symbol ge₂ id = find_symbol ge₁ id)
    {il : List InitData} {m m' : Mem} {b : Block} {p : Int}
    (h : store_init_data_list ge₁ b m p il = some m') :
    store_init_data_list ge₂ b m p il = some m' := by
  rw [store_init_data_list_eq_of_symbols ge₁ ge₂ hsym]
  exact h

/-- One matched pair of global definitions performs exactly the same memory
    allocation and initialization when the environments share symbols. -/
private theorem alloc_global_match_one
    {C F₁ V₁ F₂ V₂ : Type u} [Linker C]
    (match_fundef : C → F₁ → F₂ → Prop)
    (match_varinfo : V₁ → V₂ → Prop) (ctx : C)
    {ge₁ : T F₁ V₁} {ge₂ : T F₂ V₂}
    (hm : match_genvs (match_globdef match_fundef match_varinfo ctx) ge₁ ge₂)
    {idg₁ : Ident × Globdef F₁ V₁}
    {idg₂ : Ident × Globdef F₂ V₂}
    (hg : match_ident_globdef match_fundef match_varinfo ctx idg₁ idg₂)
    (m : Mem) : alloc_global ge₂ m idg₂ = alloc_global ge₁ m idg₁ := by
  obtain ⟨id₁, gd₁⟩ := idg₁
  obtain ⟨id₂, gd₂⟩ := idg₂
  obtain ⟨hid, hgd⟩ := hg
  change id₁ = id₂ at hid
  change match_globdef match_fundef match_varinfo ctx gd₁ gd₂ at hgd
  subst id₂
  cases hgd with
  | fun_def horder hfun => rfl
  | var_def hv =>
      cases hv with
      | @intro i₁ i₂ init ro vo hinfo =>
          simp only [alloc_global]
          cases ha : Mem.alloc m 0 (init_data_list_size init) with
          | mk m₁ b =>
              simp only
              cases hz : store_zeros m₁ b 0 (init_data_list_size init) with
              | none => rfl
              | some m₂ =>
                  change (store_init_data_list ge₂ b m₂ 0 init).bind
                    (fun m₃ => Mem.drop_perm m₃ b 0
                      (init_data_list_size init)
                      (if vo then .Nonempty else if ro then .Readable else .Writable)) =
                    (store_init_data_list ge₁ b m₂ 0 init).bind
                    (fun m₃ => Mem.drop_perm m₃ b 0
                      (init_data_list_size init)
                      (if vo then .Nonempty else if ro then .Readable else .Writable))
                  rw [store_init_data_list_eq_of_symbols ge₁ ge₂
                    hm.mge_symb]

/-- `Globalenvs.alloc_globals_match`: related definition lists construct the
    same memory in related global environments. -/
theorem alloc_globals_match {C F₁ V₁ F₂ V₂ : Type u} [Linker C]
    (match_fundef : C → F₁ → F₂ → Prop)
    (match_varinfo : V₁ → V₂ → Prop) (ctx : C)
    {p : Program F₁ V₁} {tp : Program F₂ V₂}
    (hprog : match_program_gen match_fundef match_varinfo ctx p tp)
    {gl₁ : List (Ident × Globdef F₁ V₁)}
    {gl₂ : List (Ident × Globdef F₂ V₂)}
    (hgl : ListForall2
      (match_ident_globdef match_fundef match_varinfo ctx) gl₁ gl₂)
    {m m' : Mem}
    (h : alloc_globals (globalenv p) m gl₁ = some m') :
    alloc_globals (globalenv tp) m gl₂ = some m' := by
  let hm := globalenvs_match match_fundef match_varinfo ctx p tp hprog
  induction hgl generalizing m with
  | nil => exact h
  | @cons idg₁ idg₂ gl₁ gl₂ hhead htail ih =>
      simp only [alloc_globals] at h ⊢
      cases hs : alloc_global (globalenv p) m idg₁ with
      | none => simp [hs] at h
      | some m₁ =>
          simp only [hs] at h
          have heq : alloc_global (globalenv tp) m idg₂ =
              alloc_global (globalenv p) m idg₁ :=
            alloc_global_match_one match_fundef match_varinfo ctx hm hhead m
          rw [heq, hs]
          exact ih h

/-- `Globalenvs.init_mem_match`: related programs have identical initial
    memories whenever source initialization succeeds. -/
theorem init_mem_match {C F₁ V₁ F₂ V₂ : Type u} [Linker C]
    (match_fundef : C → F₁ → F₂ → Prop)
    (match_varinfo : V₁ → V₂ → Prop) (ctx : C)
    {p : Program F₁ V₁} {tp : Program F₂ V₂}
    (hprog : match_program_gen match_fundef match_varinfo ctx p tp)
    {m : Mem} (h : init_mem p = some m) : init_mem tp = some m := by
  exact alloc_globals_match match_fundef match_varinfo ctx hprog hprog.1 h

/-! ### Specializations to partial and total function transformations -/

/-- `Globalenvs.find_funct_ptr_transf_partial`. -/
theorem find_funct_ptr_transf_partial {A B V : Type u}
    [Linker (Program A V)] (transf : A → Res B)
    {p : Program A V} {tp : Program B V}
    (hprog : match_program (fun _ f tf => transf f = .ok tf)
      (fun v₁ v₂ : V => v₁ = v₂) p tp)
    {b : Block} {f : A} (hfind : find_funct_ptr (globalenv p) b = some f) :
    ∃ tf, find_funct_ptr (globalenv tp) b = some tf ∧ transf f = .ok tf := by
  obtain ⟨cu, tf, ht, htransf, hle⟩ :=
    find_funct_ptr_match (fun _ f tf => transf f = .ok tf)
      (fun v₁ v₂ : V => v₁ = v₂) p hprog hfind
  exact ⟨tf, ht, htransf⟩

/-- `Globalenvs.find_funct_transf_partial`. -/
theorem find_funct_transf_partial {A B V : Type u}
    [Linker (Program A V)] (transf : A → Res B)
    {p : Program A V} {tp : Program B V}
    (hprog : match_program (fun _ f tf => transf f = .ok tf)
      (fun v₁ v₂ : V => v₁ = v₂) p tp)
    {v : Val} {f : A} (hfind : find_funct (globalenv p) v = some f) :
    ∃ tf, find_funct (globalenv tp) v = some tf ∧ transf f = .ok tf := by
  obtain ⟨cu, tf, ht, htransf, hle⟩ :=
    find_funct_match (fun _ f tf => transf f = .ok tf)
      (fun v₁ v₂ : V => v₁ = v₂) p hprog hfind
  exact ⟨tf, ht, htransf⟩

/-- `Globalenvs.find_symbol_transf_partial`. -/
theorem find_symbol_transf_partial {A B V : Type u}
    [Linker (Program A V)] (transf : A → Res B)
    {p : Program A V} {tp : Program B V}
    (hprog : match_program (fun _ f tf => transf f = .ok tf)
      (fun v₁ v₂ : V => v₁ = v₂) p tp) (id : Ident) :
    find_symbol (globalenv tp) id = find_symbol (globalenv p) id :=
  (globalenvs_match (fun _ f tf => transf f = .ok tf)
    (fun v₁ v₂ : V => v₁ = v₂) p p tp hprog).mge_symb id

/-- `Globalenvs.senv_transf_partial`. -/
theorem senv_transf_partial {A B V : Type u}
    [Linker (Program A V)] (transf : A → Res B)
    {p : Program A V} {tp : Program B V}
    (hprog : match_program (fun _ f tf => transf f = .ok tf)
      (fun v₁ v₂ : V => v₁ = v₂) p tp) :
    Senv.equiv (to_senv (globalenv p)) (to_senv (globalenv tp)) :=
  senv_match (fun _ f tf => transf f = .ok tf)
    (fun v₁ v₂ : V => v₁ = v₂) p p tp hprog

/-- `Globalenvs.init_mem_transf_partial`. -/
theorem init_mem_transf_partial {A B V : Type u}
    [Linker (Program A V)] (transf : A → Res B)
    {p : Program A V} {tp : Program B V}
    (hprog : match_program (fun _ f tf => transf f = .ok tf)
      (fun v₁ v₂ : V => v₁ = v₂) p tp)
    {m : Mem} (h : init_mem p = some m) : init_mem tp = some m :=
  init_mem_match (fun _ f tf => transf f = .ok tf)
    (fun v₁ v₂ : V => v₁ = v₂) p hprog h

/-- `Globalenvs.find_funct_ptr_transf`. -/
theorem find_funct_ptr_transf {A B V : Type u}
    [Linker (Program A V)] (transf : A → B)
    {p : Program A V} {tp : Program B V}
    (hprog : match_program (fun _ f tf => tf = transf f)
      (fun v₁ v₂ : V => v₁ = v₂) p tp)
    {b : Block} {f : A} (hfind : find_funct_ptr (globalenv p) b = some f) :
    find_funct_ptr (globalenv tp) b = some (transf f) := by
  obtain ⟨cu, tf, ht, heq, hle⟩ :=
    find_funct_ptr_match (fun _ f tf => tf = transf f)
      (fun v₁ v₂ : V => v₁ = v₂) p hprog hfind
  simpa [heq] using ht

/-- `Globalenvs.find_funct_transf`. -/
theorem find_funct_transf {A B V : Type u}
    [Linker (Program A V)] (transf : A → B)
    {p : Program A V} {tp : Program B V}
    (hprog : match_program (fun _ f tf => tf = transf f)
      (fun v₁ v₂ : V => v₁ = v₂) p tp)
    {v : Val} {f : A} (hfind : find_funct (globalenv p) v = some f) :
    find_funct (globalenv tp) v = some (transf f) := by
  obtain ⟨cu, tf, ht, heq, hle⟩ :=
    find_funct_match (fun _ f tf => tf = transf f)
      (fun v₁ v₂ : V => v₁ = v₂) p hprog hfind
  simpa [heq] using ht

/-- `Globalenvs.find_symbol_transf`. -/
theorem find_symbol_transf {A B V : Type u}
    [Linker (Program A V)] (transf : A → B)
    {p : Program A V} {tp : Program B V}
    (hprog : match_program (fun _ f tf => tf = transf f)
      (fun v₁ v₂ : V => v₁ = v₂) p tp) (id : Ident) :
    find_symbol (globalenv tp) id = find_symbol (globalenv p) id :=
  (globalenvs_match (fun _ f tf => tf = transf f)
    (fun v₁ v₂ : V => v₁ = v₂) p p tp hprog).mge_symb id

/-- `Globalenvs.senv_transf`. -/
theorem senv_transf {A B V : Type u}
    [Linker (Program A V)] (transf : A → B)
    {p : Program A V} {tp : Program B V}
    (hprog : match_program (fun _ f tf => tf = transf f)
      (fun v₁ v₂ : V => v₁ = v₂) p tp) :
    Senv.equiv (to_senv (globalenv p)) (to_senv (globalenv tp)) :=
  senv_match (fun _ f tf => tf = transf f)
    (fun v₁ v₂ : V => v₁ = v₂) p p tp hprog

/-- `Globalenvs.init_mem_transf`. -/
theorem init_mem_transf {A B V : Type u}
    [Linker (Program A V)] (transf : A → B)
    {p : Program A V} {tp : Program B V}
    (hprog : match_program (fun _ f tf => tf = transf f)
      (fun v₁ v₂ : V => v₁ = v₂) p tp)
    {m : Mem} (h : init_mem p = some m) : init_mem tp = some m :=
  init_mem_match (fun _ f tf => tf = transf f)
    (fun v₁ v₂ : V => v₁ = v₂) p hprog h

end Genv

end LCC
