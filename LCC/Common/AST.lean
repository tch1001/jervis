/-
  LCC — Lean C Compiler
  Port of CompCert `common/AST.v` — data types and operations shared by the
  abstract syntax trees of the intermediate languages: identifiers, machine
  types (`typ`/`xtype`), signatures, memory chunks, initialization data,
  programs and generic program transformations, external functions,
  register pairs, and builtin arguments/results.

  Conventions:
  - Coq `Z` → Lean `Int`; Coq `String` → Lean `String`.
  - Coq sumbool equalities (`typ_eq`, `chunk_eq`, `signature_eq`,
    `external_function_eq`, ...) → derived `DecidableEq` instances.
  - This CompCert revision (a354849) uses `xtype` where older releases had
    `rettype`; `proj_rettype` is `proj_xtype` here.
  - `size_chunk`/`align_chunk` and friends live in `common/Memdata.v`, not
    `AST.v`; they belong to a future `LCC/Common/Memdata.lean`.
-/
import LCC.Lib.Positive
import LCC.Lib.Coqlib
import LCC.Lib.Maps
import LCC.Lib.Integers
import LCC.Lib.Floats
import LCC.Common.Errors

namespace LCC

/-! ## Architecture parameters

  CompCert's `Archi` module is per-target (`x86/Archi.v`, ...). LCC targets
  x86-64 for now.
  TODO(archi): move to a dedicated `LCC/Archi.lean` once target
  configuration is ported; keep proofs below insensitive to the value where
  cheap (CompCert proves them by `destruct Archi.ptr64`). -/
namespace Archi

/-- `Archi.ptr64`: pointers are 64 bits wide (x86-64). -/
def ptr64 : Bool := true

end Archi

/-- CompCert `Ptrofs.int`: machine integers as wide as a pointer
    (`if Archi.ptr64 then 64 else 32` bits, hence 64 here).
    TODO(archi): move alongside `Int32`/`Int64` in `LCC.Lib.Integers`
    once the `Archi` module has a proper home. -/
abbrev Ptrofs := BitVec 64

/-! ## Syntactic elements -/

/-- `AST.ident`: identifiers (names of local variables, of global symbols
    and functions, etc.) are represented by positive integers.
    `AST.ident_eq` is the derived `DecidableEq Pos` instance. -/
abbrev Ident := Pos

/-- `AST.typ`: the intermediate languages are weakly typed, using these
    types. `typ_eq`/`list_typ_eq` are the derived `DecidableEq`. -/
inductive Typ : Type where
  | Tint      -- 32-bit integers or pointers
  | Tfloat    -- 64-bit double-precision floats
  | Tlong     -- 64-bit integers
  | Tsingle   -- 32-bit single-precision floats
  | Tany32    -- any 32-bit value
  | Tany64    -- any 64-bit value, i.e. any value
  deriving DecidableEq, Repr, Inhabited

open Typ

/-- `AST.Tptr`: the type of pointer values. -/
def Tptr : Typ := if Archi.ptr64 then Tlong else Tint

/-- `AST.typesize`. -/
def typesize : Typ → Int
  | Tint => 4
  | Tfloat => 8
  | Tlong => 8
  | Tsingle => 4
  | Tany32 => 4
  | Tany64 => 8

/-- `AST.typesize_pos`. -/
theorem typesize_pos (ty : Typ) : typesize ty > 0 := by
  cases ty <;> decide

/-- `AST.typesize_Tptr`. -/
theorem typesize_Tptr : typesize Tptr = if Archi.ptr64 then 8 else 4 := by
  unfold Tptr; cases Archi.ptr64 <;> rfl

/-- `AST.subtype`: all values of size 32 bits are also of type `Tany32`;
    all values are of type `Tany64`. -/
def subtype : Typ → Typ → Bool
  | Tint, Tint => true
  | Tlong, Tlong => true
  | Tfloat, Tfloat => true
  | Tsingle, Tsingle => true
  | Tint, Tany32 | Tsingle, Tany32 | Tany32, Tany32 => true
  | _, Tany64 => true
  | _, _ => false

/-- `AST.subtype_list`. -/
def subtype_list : List Typ → List Typ → Bool
  | [], [] => true
  | ty1 :: tys1, ty2 :: tys2 => subtype ty1 ty2 && subtype_list tys1 tys2
  | _, _ => false

/-- `AST.xtype`: more precise types used to describe function arguments
    and results. (Older CompCert releases called the result-only version
    `rettype`; `proj_rettype` is `proj_xtype` below.)
    `xtype_eq` is the derived `DecidableEq`. -/
inductive Xtype : Type where
  | Xbool            -- Boolean value (0 or 1)
  | Xint8signed      -- 8-bit signed integer
  | Xint8unsigned    -- 8-bit unsigned integer
  | Xint16signed     -- 16-bit signed integer
  | Xint16unsigned   -- 16-bit unsigned integer
  | Xint             -- 32-bit integers or pointers
  | Xfloat           -- 64-bit double-precision floats
  | Xlong            -- 64-bit integers
  | Xsingle          -- 32-bit single-precision floats
  | Xptr             -- pointers and pointer-sized integers
  | Xany32           -- any 32-bit value
  | Xany64           -- any 64-bit value, i.e. any value
  | Xvoid            -- no meaningful value
  deriving DecidableEq, Repr, Inhabited

open Xtype

/-- `AST.Xsize_t`. -/
def Xsize_t : Xtype := if Archi.ptr64 then Xlong else Xint

/-- `AST.inj_type`. -/
def inj_type : Typ → Xtype
  | Tint => Xint
  | Tfloat => Xfloat
  | Tlong => Xlong
  | Tsingle => Xsingle
  | Tany32 => Xany32
  | Tany64 => Xany64

/-- `AST.proj_xtype` (`proj_rettype` in older CompCert). -/
def proj_xtype : Xtype → Typ
  | Xbool | Xint8signed | Xint8unsigned | Xint16signed | Xint16unsigned
  | Xint => Tint
  | Xfloat => Tfloat
  | Xlong => Tlong
  | Xsingle => Tsingle
  | Xptr => Tptr
  | Xany32 => Tany32
  | Xany64 => Tany64
  | Xvoid => Tint

/-- `AST.proj_inj_type`. -/
theorem proj_inj_type (t : Typ) : proj_xtype (inj_type t) = t := by
  cases t <;> rfl

/-! ## Function signatures -/

/-- `AST.calling_convention`: additional information on which calling
    convention to use. `calling_convention_eq` is the derived
    `DecidableEq`. -/
structure CallingConvention : Type where
  mkcallconv ::
  /-- variable-arity function (+ number of fixed args) -/
  cc_vararg : Option Int
  /-- old-style unprototyped function -/
  cc_unproto : Bool
  /-- function returning a struct -/
  cc_structret : Bool
  deriving DecidableEq, Repr, Inhabited

/-- `AST.cc_default`. -/
def cc_default : CallingConvention :=
  { cc_vararg := none, cc_unproto := false, cc_structret := false }

/-- `AST.signature`: number and types of arguments, type of the returned
    value, calling convention. `signature_eq` is the derived
    `DecidableEq`. -/
structure Signature : Type where
  mksignature ::
  sig_args : List Xtype
  sig_res : Xtype
  sig_cc : CallingConvention
  deriving DecidableEq, Repr

/-- `AST.proj_sig_args`. -/
def proj_sig_args (s : Signature) : List Typ := s.sig_args.map proj_xtype

/-- `AST.proj_sig_res` (`proj_sig_res` over `rettype` in older CompCert). -/
def proj_sig_res (s : Signature) : Typ := proj_xtype s.sig_res

/-- `AST.signature_main`: `[ ---> Xint ]`.
    (The `asttyp_scope` notations are not ported; signatures are spelled
    out with `mksignature`.) -/
def signature_main : Signature := ⟨[], Xint, cc_default⟩

/-! ## Memory chunks -/

/-- `AST.memory_chunk`: memory accesses are annotated by a chunk
    indicating type, size and signedness of the memory access.
    `chunk_eq` is the derived `DecidableEq`.
    (`size_chunk`/`align_chunk` etc. live in `common/Memdata.v` and will be
    ported with it.) -/
inductive MemoryChunk : Type where
  | Mbool           -- 8-bit integer containing 0 or 1
  | Mint8signed     -- 8-bit signed integer
  | Mint8unsigned   -- 8-bit unsigned integer
  | Mint16signed    -- 16-bit signed integer
  | Mint16unsigned  -- 16-bit unsigned integer
  | Mint32          -- 32-bit integer, or pointer
  | Mint64          -- 64-bit integer
  | Mfloat32        -- 32-bit single-precision float
  | Mfloat64        -- 64-bit double-precision float
  | Many32          -- any value that fits in 32 bits
  | Many64          -- any value
  deriving DecidableEq, Repr, Inhabited

open MemoryChunk

/-- `AST.Mptr`: the chunk for pointer values. -/
def Mptr : MemoryChunk := if Archi.ptr64 then Mint64 else Mint32

/-- `AST.type_of_chunk`. -/
def type_of_chunk : MemoryChunk → Typ
  | Mbool => Tint
  | Mint8signed => Tint
  | Mint8unsigned => Tint
  | Mint16signed => Tint
  | Mint16unsigned => Tint
  | Mint32 => Tint
  | Mint64 => Tlong
  | Mfloat32 => Tsingle
  | Mfloat64 => Tfloat
  | Many32 => Tany32
  | Many64 => Tany64

/-- `AST.type_of_Mptr`. -/
theorem type_of_Mptr : type_of_chunk Mptr = Tptr := by
  unfold Mptr Tptr; cases Archi.ptr64 <;> rfl

/-- `AST.xtype_of_chunk` (`rettype_of_chunk` in older CompCert). -/
def xtype_of_chunk : MemoryChunk → Xtype
  | Mbool => Xbool
  | Mint8signed => Xint8signed
  | Mint8unsigned => Xint8unsigned
  | Mint16signed => Xint16signed
  | Mint16unsigned => Xint16unsigned
  | Mint32 => Xint
  | Mint64 => Xlong
  | Mfloat32 => Xsingle
  | Mfloat64 => Xfloat
  | Many32 => Xany32
  | Many64 => Xany64

/-- `AST.proj_xtype_of_chunk`. -/
theorem proj_xtype_of_chunk (chunk : MemoryChunk) :
    proj_xtype (xtype_of_chunk chunk) = type_of_chunk chunk := by
  cases chunk <;> rfl

/-- `AST.chunk_of_type`: the chunk that is appropriate to store and reload
    a value of the given type, without losing information. -/
def chunk_of_type : Typ → MemoryChunk
  | Tint => Mint32
  | Tfloat => Mfloat64
  | Tlong => Mint64
  | Tsingle => Mfloat32
  | Tany32 => Many32
  | Tany64 => Many64

/-- `AST.chunk_of_Tptr`. -/
theorem chunk_of_Tptr : chunk_of_type Tptr = Mptr := by
  unfold Mptr Tptr; cases Archi.ptr64 <;> rfl

/-! ## Initialization data for global variables -/

/-- `AST.init_data`. -/
inductive InitData : Type where
  | Init_int8 : Int32 → InitData
  | Init_int16 : Int32 → InitData
  | Init_int32 : Int32 → InitData
  | Init_int64 : Int64 → InitData
  | Init_float32 : Float32' → InitData
  | Init_float64 : Float → InitData
  | Init_space : Int → InitData
  | Init_addrof : Ident → Ptrofs → InitData  -- address of symbol + offset
  deriving DecidableEq, Repr

/-- `AST.init_data_size`. -/
def init_data_size : InitData → Int
  | .Init_int8 _ => 1
  | .Init_int16 _ => 2
  | .Init_int32 _ => 4
  | .Init_int64 _ => 8
  | .Init_float32 _ => 4
  | .Init_float64 _ => 8
  | .Init_addrof _ _ => if Archi.ptr64 then 8 else 4
  | .Init_space n => max n 0

/-- `AST.init_data_list_size`. -/
def init_data_list_size : List InitData → Int
  | [] => 0
  | i :: il' => init_data_size i + init_data_list_size il'

/-- `AST.init_data_size_pos`. -/
theorem init_data_size_pos (i : InitData) : init_data_size i ≥ 0 := by
  cases i <;> simp only [init_data_size] <;> first
    | decide
    | omega
    | (cases Archi.ptr64 <;> simp)

/-- `AST.init_data_list_size_pos`. -/
theorem init_data_list_size_pos (il : List InitData) :
    init_data_list_size il ≥ 0 := by
  induction il with
  | nil => simp [init_data_list_size]
  | cons i il ih =>
    have := init_data_size_pos i
    simp only [init_data_list_size]
    omega

/-! ## Programs -/

/-- `AST.globvar`: information attached to global variables. -/
structure Globvar (V : Type u) : Type u where
  mkglobvar ::
  /-- language-dependent info, e.g. a type -/
  gvar_info : V
  /-- initialization data -/
  gvar_init : List InitData
  /-- read-only variable? (const) -/
  gvar_readonly : Bool
  /-- volatile variable? -/
  gvar_volatile : Bool
  deriving Repr

/-- `AST.globdef`: a global definition is either a global function or a
    global variable. -/
inductive Globdef (F : Type u) (V : Type u) : Type u where
  | Gfun (f : F)
  | Gvar (v : Globvar V)
  deriving Repr

/-- `AST.program`: whole programs consist of global definitions, public
    names, and the name of the `main` entry point. -/
structure Program (F : Type u) (V : Type u) : Type u where
  mkprogram ::
  prog_defs : List (Ident × Globdef F V)
  prog_public : List Ident
  prog_main : Ident
  deriving Repr

variable {F V : Type u}

/-- `AST.prog_defs_names`. -/
def prog_defs_names (p : Program F V) : List Ident :=
  p.prog_defs.map Prod.fst

namespace PTree

/-! `PTree_Properties.of_list` and the lemmas about it that `AST.v` uses
    for `prog_defmap`.
    TODO(maps): move to `LCC/Lib/Maps.lean` when the rest of
    `PTree_Properties` (fold/elements-based) is ported. -/

variable {A : Type u}

/-- `PTree_Properties.of_list`: build a trie from an association list;
    if several entries share a key, the last one wins. -/
def of_list (l : List (Pos × A)) : t A :=
  l.foldl (fun m kv => set kv.1 kv.2 m) (empty A)

private theorem foldl_set_in {l : List (Pos × A)} :
    ∀ {m : t A} {id : Pos} {v : A},
    get id (l.foldl (fun m kv => set kv.1 kv.2 m) m) = some v →
    (id, v) ∈ l ∨ get id m = some v := by
  induction l with
  | nil => exact fun h => Or.inr h
  | cons kv l' ih =>
    intro m id v h
    obtain ⟨k, x⟩ := kv
    simp only [List.foldl_cons] at h
    rcases ih h with hmem | hget
    · exact Or.inl (List.mem_cons_of_mem _ hmem)
    · rw [gsspec] at hget
      split at hget
      · rename_i e
        cases hget
        subst e
        exact Or.inl (List.Mem.head _)
      · exact Or.inr hget

private theorem foldl_set_dom {l : List (Pos × A)} :
    ∀ {m : t A} {id : Pos},
    (id ∈ l.map Prod.fst ∨ ∃ v, get id m = some v) →
    ∃ v, get id (l.foldl (fun m kv => set kv.1 kv.2 m) m) = some v := by
  induction l with
  | nil =>
    intro m id h
    rcases h with h | h
    · simp at h
    · exact h
  | cons kv l' ih =>
    intro m id h
    obtain ⟨k, x⟩ := kv
    simp only [List.foldl_cons]
    apply ih
    by_cases e : id = k
    · subst e
      exact Or.inr ⟨x, gss id x m⟩
    · rcases h with h | ⟨v, hv⟩
      · simp only [List.map_cons, List.mem_cons] at h
        rcases h with h | h
        · exact absurd h e
        · exact Or.inl h
      · exact Or.inr ⟨v, by rw [gso id k x m e]; exact hv⟩

private theorem foldl_set_notin {l : List (Pos × A)} :
    ∀ {m : t A} {id : Pos}, id ∉ l.map Prod.fst →
    get id (l.foldl (fun m kv => set kv.1 kv.2 m) m) = get id m := by
  induction l with
  | nil => exact fun _ => rfl
  | cons kv l' ih =>
    intro m id h
    obtain ⟨k, x⟩ := kv
    simp only [List.map_cons, List.mem_cons, not_or] at h
    obtain ⟨hne, hnin⟩ := h
    simp only [List.foldl_cons]
    rw [ih hnin, gso id k x m hne]

/-- `PTree_Properties.in_of_list`. -/
theorem in_of_list {l : List (Pos × A)} {id : Pos} {v : A}
    (h : get id (of_list l) = some v) : (id, v) ∈ l := by
  rcases foldl_set_in h with hmem | hget
  · exact hmem
  · rw [gempty] at hget; cases hget

/-- `PTree_Properties.of_list_dom`. -/
theorem of_list_dom {l : List (Pos × A)} {id : Pos}
    (h : id ∈ l.map Prod.fst) : ∃ v, get id (of_list l) = some v :=
  foldl_set_dom (Or.inl h)

/-- `PTree_Properties.of_list_unique`. -/
theorem of_list_unique (id : Pos) (g : A) (l1 l2 : List (Pos × A))
    (h : id ∉ l2.map Prod.fst) :
    get id (of_list (l1 ++ (id, g) :: l2)) = some g := by
  unfold of_list
  rw [List.foldl_append]
  simp only [List.foldl_cons]
  rw [foldl_set_notin h, gss]

private theorem foldl_set_norepet {l : List (Pos × A)} :
    ∀ {m : t A} {id : Pos} {v : A},
    (l.map Prod.fst).Nodup → (id, v) ∈ l →
    get id (l.foldl (fun m kv => set kv.1 kv.2 m) m) = some v := by
  induction l with
  | nil => intro _ _ _ _ hin; cases hin
  | cons kv l' ih =>
    intro m id v hnr hin
    obtain ⟨k, x⟩ := kv
    simp only [List.map_cons, List.nodup_cons] at hnr
    obtain ⟨hknotin, hnr'⟩ := hnr
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hin with heq | hmem
    · cases heq
      rw [foldl_set_notin hknotin, gss]
    · exact ih hnr' hmem

/-- `PTree_Properties.of_list_norepet`. -/
theorem of_list_norepet {l : List (Pos × A)} {id : Pos} {v : A}
    (hnr : (l.map Prod.fst).Nodup) (hin : (id, v) ∈ l) :
    get id (of_list l) = some v :=
  foldl_set_norepet hnr hin

/-- `PTree_Properties.of_list_elements`: rebuilding a tree from its canonical
    element list preserves every lookup. -/
theorem of_list_elements (m : t A) (id : Pos) :
    get id (of_list (elements m)) = get id m := by
  cases hm : get id m with
  | none =>
      cases hl : get id (of_list (elements m)) with
      | none => rfl
      | some v =>
          have hin : (id, v) ∈ elements m := in_of_list hl
          have horig := elements_complete m id v hin
          rw [hm] at horig
          contradiction
  | some v =>
      have toNodup : ∀ {l : List Pos}, ListNorepet l → l.Nodup := by
        intro l hnr'
        induction hnr' with
        | nil => exact .nil
        | cons hnot _ ih =>
            exact .cons (fun a ha he => by subst a; exact hnot ha) ih
      have hnr : ((elements m).map Prod.fst).Nodup :=
        toNodup (elements_keys_norepet m)
      exact of_list_norepet hnr (elements_correct m id v hm)

end PTree

/-- `AST.prog_defmap`: the definition map of a program, mapping names of
    globals to their definitions. If several definitions have the same
    name, the one appearing last in `p.prog_defs` wins. -/
def prog_defmap (p : Program F V) : PTree.t (Globdef F V) :=
  PTree.of_list p.prog_defs

/-- `AST.in_prog_defmap`. -/
theorem in_prog_defmap {p : Program F V} {id : Ident} {g : Globdef F V}
    (h : PTree.get id (prog_defmap p) = some g) : (id, g) ∈ p.prog_defs :=
  PTree.in_of_list h

/-- `AST.prog_defmap_dom`. -/
theorem prog_defmap_dom {p : Program F V} {id : Ident}
    (h : id ∈ prog_defs_names p) :
    ∃ g, PTree.get id (prog_defmap p) = some g :=
  PTree.of_list_dom h

/-- `AST.prog_defmap_unique`. -/
theorem prog_defmap_unique (p : Program F V)
    (defs1 : List (Ident × Globdef F V)) (id : Ident) (g : Globdef F V)
    (defs2 : List (Ident × Globdef F V))
    (heq : p.prog_defs = defs1 ++ (id, g) :: defs2)
    (h : id ∉ defs2.map Prod.fst) :
    PTree.get id (prog_defmap p) = some g := by
  unfold prog_defmap
  rw [heq]
  exact PTree.of_list_unique id g defs1 defs2 h

/-- `AST.prog_defmap_norepet` (`list_norepet` → `List.Nodup`). -/
theorem prog_defmap_norepet (p : Program F V) (id : Ident) (g : Globdef F V)
    (hnr : (prog_defs_names p).Nodup) (hin : (id, g) ∈ p.prog_defs) :
    PTree.get id (prog_defmap p) = some g :=
  PTree.of_list_norepet hnr hin

/-! ## Generic transformations over programs -/

section TRANSF_PROGRAM

variable {A B V : Type u} (transf : A → B)

/-- `AST.transform_program_globdef`. -/
def transform_program_globdef : Ident × Globdef A V → Ident × Globdef B V
  | (id, .Gfun f) => (id, .Gfun (transf f))
  | (id, .Gvar v) => (id, .Gvar v)

/-- `AST.transform_program`: apply a code transformation to all function
    descriptions, leaving the other parts of the program unchanged. -/
def transform_program (p : Program A V) : Program B V :=
  ⟨p.prog_defs.map (transform_program_globdef transf),
   p.prog_public, p.prog_main⟩

end TRANSF_PROGRAM

section TRANSF_PROGRAM_GEN

variable {A B V W : Type u}
variable (transf_fun : Ident → A → Res B) (transf_var : Ident → V → Res W)

/-- `AST.transf_globvar`. -/
def transf_globvar (i : Ident) (g : Globvar V) : Res (Globvar W) := do
  let info' ← transf_var i g.gvar_info
  return ⟨info', g.gvar_init, g.gvar_readonly, g.gvar_volatile⟩

/-- `AST.transf_globdefs`. -/
def transf_globdefs :
    List (Ident × Globdef A V) → Res (List (Ident × Globdef B W))
  | [] => .ok []
  | (id, .Gfun f) :: l' =>
    match transf_fun id f with
    | .error m => .error (.MSG "In function " :: .CTX id :: .MSG ": " :: m)
    | .ok tf => do
      let tl' ← transf_globdefs l'
      return (id, .Gfun tf) :: tl'
  | (id, .Gvar v) :: l' =>
    match transf_globvar transf_var id v with
    | .error m => .error (.MSG "In variable " :: .CTX id :: .MSG ": " :: m)
    | .ok tv => do
      let tl' ← transf_globdefs l'
      return (id, .Gvar tv) :: tl'

/-- `AST.transform_partial_program2`: general program transformation where
    both function definitions and variable information can be transformed,
    with failure allowed, given the name of each global. -/
def transform_partial_program2 (p : Program A V) : Res (Program B W) := do
  let gl' ← transf_globdefs transf_fun transf_var p.prog_defs
  return ⟨gl', p.prog_public, p.prog_main⟩

end TRANSF_PROGRAM_GEN

/-- `AST.transform_partial_program`: special case of
    `transform_partial_program2` where only function definitions are
    transformed. -/
def transform_partial_program {A B V : Type u} (transf_fun : A → Res B)
    (p : Program A V) : Res (Program B V) :=
  transform_partial_program2 (fun _ f => transf_fun f) (fun _ v => .ok v) p

/-- `AST.transform_program_partial_program`: a total transformation viewed
    as a partial one always succeeds.
    (The `transform_partial_program_function`-style lemmas of older
    CompCert releases are gone from this revision's `AST.v` — subsumed by
    the `match_program` machinery of `common/Globalenvs.v`/`Linking.v`;
    they will be ported with those files.) -/
theorem transform_program_partial_program {A B V : Type u}
    (transf_fun : A → B) (p : Program A V) :
    transform_partial_program (fun f => .ok (transf_fun f)) p
      = .ok (transform_program transf_fun p) := by
  have EQ : ∀ l : List (Ident × Globdef A V),
      transf_globdefs (fun _ f => Res.ok (transf_fun f))
          (fun _ (v : V) => Res.ok v) l
        = .ok (l.map (transform_program_globdef transf_fun)) := by
    intro l
    induction l with
    | nil => rfl
    | cons idg l ih =>
      obtain ⟨id, g⟩ := idg
      cases g <;>
        simp [transf_globdefs, transf_globvar, ih, transform_program_globdef,
          Res.bind]
  simp [transform_partial_program, transform_partial_program2, EQ,
    transform_program, Res.bind]

/-! ## External functions -/

/-- `AST.external_function`: system calls, compiler built-ins, and other
    functions defined outside the program. (Coq `string` → `String`.)
    `external_function_eq` is the derived `DecidableEq`. -/
inductive ExternalFunction : Type where
  /-- A system call or library function. Produces an event in the trace. -/
  | EF_external (name : String) (sg : Signature)
  /-- A compiler built-in function. Behaves like an external, but can be
      inlined by the compiler. -/
  | EF_builtin (name : String) (sg : Signature)
  /-- A function from the run-time library. Behaves like an external, but
      must not be redefined. -/
  | EF_runtime (name : String) (sg : Signature)
  /-- A volatile read operation. -/
  | EF_vload (chunk : MemoryChunk)
  /-- A volatile store operation. -/
  | EF_vstore (chunk : MemoryChunk)
  /-- Dynamic memory allocation. -/
  | EF_malloc
  /-- Dynamic memory deallocation. -/
  | EF_free
  /-- Block copy of `sz` bytes between `al`-aligned addresses. -/
  | EF_memcpy (sz : Int) (al : Int)
  /-- A programmer-supplied annotation, producing an event. -/
  | EF_annot (kind : Pos) (text : String) (targs : List Typ)
  /-- An annotation taking and returning one argument. -/
  | EF_annot_val (kind : Pos) (text : String) (targ : Typ)
  /-- Inline `asm` statements. -/
  | EF_inline_asm (text : String) (sg : Signature) (clobbers : List String)
  /-- Debugging information transport; produces no observable event. -/
  | EF_debug (kind : Pos) (text : Ident) (targs : List Typ)
  deriving DecidableEq, Repr

/-- `AST.ef_sig`: the type signature of an external function. -/
def ef_sig : ExternalFunction → Signature
  | .EF_external _ sg => sg
  | .EF_builtin _ sg => sg
  | .EF_runtime _ sg => sg
  | .EF_vload chunk => ⟨[Xptr], xtype_of_chunk chunk, cc_default⟩
  | .EF_vstore chunk => ⟨[Xptr, xtype_of_chunk chunk], Xvoid, cc_default⟩
  | .EF_malloc => ⟨[Xsize_t], Xptr, cc_default⟩
  | .EF_free => ⟨[Xptr], Xvoid, cc_default⟩
  | .EF_memcpy _ _ => ⟨[Xptr, Xptr], Xvoid, cc_default⟩
  | .EF_annot _ _ targs => ⟨targs.map inj_type, Xvoid, cc_default⟩
  | .EF_annot_val _ _ targ => ⟨[inj_type targ], inj_type targ, cc_default⟩
  | .EF_inline_asm _ sg _ => sg
  | .EF_debug _ _ targs => ⟨targs.map inj_type, Xvoid, cc_default⟩

/-- `AST.ef_inline`: whether the external function should be inlined by
    the compiler. -/
def ef_inline : ExternalFunction → Bool
  | .EF_external _ _ => false
  | .EF_builtin _ _ => true
  | .EF_runtime _ _ => false
  | .EF_vload _ => true
  | .EF_vstore _ => true
  | .EF_malloc => false
  | .EF_free => false
  | .EF_memcpy _ _ => true
  | .EF_annot _ _ _ => true
  | .EF_annot_val _ _ _ => true
  | .EF_inline_asm _ _ _ => true
  | .EF_debug _ _ _ => true

/-- `AST.ef_reloads`: whether the external function must reload its
    arguments. -/
def ef_reloads : ExternalFunction → Bool
  | .EF_annot _ _ _ => false
  | .EF_debug _ _ _ => false
  | _ => true

/-- `AST.fundef`: function definitions are the union of internal and
    external functions. -/
inductive Fundef (F : Type u) : Type u where
  | Internal : F → Fundef F
  | External : ExternalFunction → Fundef F
  deriving Repr

/-- `AST.transf_fundef`. -/
def transf_fundef {A B : Type u} (transf : A → B) : Fundef A → Fundef B
  | .Internal f => .Internal (transf f)
  | .External ef => .External ef

/-- `AST.transf_partial_fundef`. -/
def transf_partial_fundef {A B : Type u} (transf_partial : A → Res B) :
    Fundef A → Res (Fundef B)
  | .Internal f => do
    let f' ← transf_partial f
    return .Internal f'
  | .External ef => .ok (.External ef)

/-! ## Register pairs -/

/-- `AST.rpair`: in some intermediate languages (LTL, Mach), 64-bit
    integers can be split into two 32-bit halves held in a pair of
    registers. -/
inductive Rpair (A : Type u) : Type u where
  | One (r : A)
  | Twolong (rhi rlo : A)
  deriving DecidableEq, Repr

/-- `AST.typ_rpair`. -/
def typ_rpair {A : Type u} (typ_of : A → Typ) : Rpair A → Typ
  | .One r => typ_of r
  | .Twolong _ _ => Tlong

/-- `AST.map_rpair`. -/
def map_rpair {A B : Type u} (f : A → B) : Rpair A → Rpair B
  | .One r => .One (f r)
  | .Twolong rhi rlo => .Twolong (f rhi) (f rlo)

/-- `AST.regs_of_rpair`. -/
def regs_of_rpair {A : Type u} : Rpair A → List A
  | .One r => [r]
  | .Twolong rhi rlo => [rhi, rlo]

/-- `AST.regs_of_rpairs`. -/
def regs_of_rpairs {A : Type u} : List (Rpair A) → List A
  | [] => []
  | p :: l => regs_of_rpair p ++ regs_of_rpairs l

/-- `AST.in_regs_of_rpairs`. -/
theorem in_regs_of_rpairs {A : Type u} {x : A} {p : Rpair A}
    (h : x ∈ regs_of_rpair p) :
    ∀ {l : List (Rpair A)}, p ∈ l → x ∈ regs_of_rpairs l := by
  intro l
  induction l with
  | nil => intro hc; cases hc
  | cons a l ih =>
    intro hmem
    simp only [regs_of_rpairs, List.mem_append]
    rcases List.mem_cons.mp hmem with heq | hmem'
    · subst heq; exact Or.inl h
    · exact Or.inr (ih hmem')

/-- `AST.in_regs_of_rpairs_inv`. -/
theorem in_regs_of_rpairs_inv {A : Type u} {x : A} :
    ∀ {l : List (Rpair A)}, x ∈ regs_of_rpairs l →
    ∃ p, p ∈ l ∧ x ∈ regs_of_rpair p := by
  intro l
  induction l with
  | nil => intro hc; cases hc
  | cons a l ih =>
    intro h
    rcases List.mem_append.mp h with h | h
    · exact ⟨a, List.Mem.head _, h⟩
    · obtain ⟨p, hp, hx⟩ := ih h
      exact ⟨p, List.mem_cons_of_mem _ hp, hx⟩

/-- `AST.forall_rpair`. -/
def forall_rpair {A : Type u} (P : A → Prop) : Rpair A → Prop
  | .One r => P r
  | .Twolong rhi rlo => P rhi ∧ P rlo

/-! ## Arguments and results to builtin functions -/

/-- `AST.builtin_arg`. `eq_builtin_arg` is the derived `DecidableEq`. -/
inductive BuiltinArg (A : Type u) : Type u where
  | BA (x : A)
  | BA_int (n : Int32)
  | BA_long (n : Int64)
  | BA_float (f : Float)
  | BA_single (f : Float32')
  | BA_loadstack (chunk : MemoryChunk) (ofs : Ptrofs)
  | BA_addrstack (ofs : Ptrofs)
  | BA_loadglobal (chunk : MemoryChunk) (id : Ident) (ofs : Ptrofs)
  | BA_addrglobal (id : Ident) (ofs : Ptrofs)
  | BA_splitlong (hi lo : BuiltinArg A)
  | BA_addptr (a1 a2 : BuiltinArg A)
  deriving DecidableEq, Repr

/-- `AST.builtin_res`. `eq_builtin_res` is the derived `DecidableEq`. -/
inductive BuiltinRes (A : Type u) : Type u where
  | BR (x : A)
  | BR_none
  | BR_splitlong (hi lo : BuiltinRes A)
  deriving DecidableEq, Repr

/-- `AST.globals_of_builtin_arg`. -/
def globals_of_builtin_arg {A : Type u} : BuiltinArg A → List Ident
  | .BA_loadglobal _ id _ => [id]
  | .BA_addrglobal id _ => [id]
  | .BA_splitlong hi lo =>
      globals_of_builtin_arg hi ++ globals_of_builtin_arg lo
  | .BA_addptr a1 a2 =>
      globals_of_builtin_arg a1 ++ globals_of_builtin_arg a2
  | _ => []

/-- `AST.globals_of_builtin_args`. -/
def globals_of_builtin_args {A : Type u} (al : List (BuiltinArg A)) :
    List Ident :=
  al.foldr (fun a l => globals_of_builtin_arg a ++ l) []

/-- `AST.params_of_builtin_arg`. -/
def params_of_builtin_arg {A : Type u} : BuiltinArg A → List A
  | .BA x => [x]
  | .BA_splitlong hi lo =>
      params_of_builtin_arg hi ++ params_of_builtin_arg lo
  | .BA_addptr a1 a2 =>
      params_of_builtin_arg a1 ++ params_of_builtin_arg a2
  | _ => []

/-- `AST.params_of_builtin_args`. -/
def params_of_builtin_args {A : Type u} (al : List (BuiltinArg A)) : List A :=
  al.foldr (fun a l => params_of_builtin_arg a ++ l) []

/-- `AST.params_of_builtin_res`. -/
def params_of_builtin_res {A : Type u} : BuiltinRes A → List A
  | .BR x => [x]
  | .BR_none => []
  | .BR_splitlong hi lo =>
      params_of_builtin_res hi ++ params_of_builtin_res lo

/-- `AST.map_builtin_arg`. -/
def map_builtin_arg {A B : Type u} (f : A → B) :
    BuiltinArg A → BuiltinArg B
  | .BA x => .BA (f x)
  | .BA_int n => .BA_int n
  | .BA_long n => .BA_long n
  | .BA_float n => .BA_float n
  | .BA_single n => .BA_single n
  | .BA_loadstack chunk ofs => .BA_loadstack chunk ofs
  | .BA_addrstack ofs => .BA_addrstack ofs
  | .BA_loadglobal chunk id ofs => .BA_loadglobal chunk id ofs
  | .BA_addrglobal id ofs => .BA_addrglobal id ofs
  | .BA_splitlong hi lo =>
      .BA_splitlong (map_builtin_arg f hi) (map_builtin_arg f lo)
  | .BA_addptr a1 a2 =>
      .BA_addptr (map_builtin_arg f a1) (map_builtin_arg f a2)

/-- `AST.map_builtin_res`. -/
def map_builtin_res {A B : Type u} (f : A → B) :
    BuiltinRes A → BuiltinRes B
  | .BR x => .BR (f x)
  | .BR_none => .BR_none
  | .BR_splitlong hi lo =>
      .BR_splitlong (map_builtin_res f hi) (map_builtin_res f lo)

/-- `AST.builtin_arg_constraint`: which kinds of builtin arguments are
    supported by which external function. -/
inductive BuiltinArgConstraint : Type where
  | OK_default
  | OK_const
  | OK_addrstack
  | OK_addressing
  | OK_all
  deriving DecidableEq, Repr, Inhabited

end LCC
