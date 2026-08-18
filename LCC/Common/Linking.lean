/-
  LCC — Lean C Compiler
  Port of the relational program-transformation foundation from
  CompCert `common/Linking.v`.

  This first slice contains the generic linker interface and the
  `match_program_gen` family used by `Globalenvs.v`.  Concrete syntactic
  linkers and the executable program-linking algorithm follow in later
  slices.
-/
import LCC.Common.AST

namespace LCC

universe u

/-! ## Generic syntactic linkers -/

/-- `Linking.Linker`: a partial linking operation together with the preorder
    describing when a component is included in a linked result. -/
class Linker (A : Type u) where
  link : A → A → Option A
  linkorder : A → A → Prop
  linkorder_refl : ∀ x, linkorder x x
  linkorder_trans : ∀ {x y z}, linkorder x y → linkorder y z → linkorder x z
  link_linkorder : ∀ {x y z}, link x y = some z →
    linkorder x z ∧ linkorder y z

/-- Unqualified projection corresponding to CompCert's `link`. -/
def link {A : Type u} [Linker A] : A → A → Option A := Linker.link

/-- Unqualified projection corresponding to CompCert's `linkorder`. -/
def linkorder {A : Type u} [Linker A] : A → A → Prop := Linker.linkorder

theorem linkorder_refl {A : Type u} [Linker A] (x : A) : linkorder x x :=
  Linker.linkorder_refl x

theorem linkorder_trans {A : Type u} [Linker A] {x y z : A}
    (hxy : linkorder x y) (hyz : linkorder y z) : linkorder x z :=
  Linker.linkorder_trans hxy hyz

theorem link_linkorder {A : Type u} [Linker A] {x y z : A}
    (h : link x y = some z) : linkorder x z ∧ linkorder y z :=
  Linker.link_linkorder h

/-! ## Basic concrete linkers -/

/-- `Linking.link_fundef`. -/
def link_fundef {F : Type u} : Fundef F → Fundef F → Option (Fundef F)
  | .Internal _, .Internal _ => none
  | .External ef₁, .External ef₂ =>
      if ef₁ = ef₂ then some (.External ef₁) else none
  | .Internal f, .External (.EF_external _ _) => some (.Internal f)
  | .External (.EF_external _ _), .Internal f => some (.Internal f)
  | .Internal _, .External _ => none
  | .External _, .Internal _ => none

/-- `Linking.linkorder_fundef`. -/
inductive linkorder_fundef {F : Type u} : Fundef F → Fundef F → Prop where
  | refl (fd : Fundef F) : linkorder_fundef fd fd
  | ext_int (f : F) (id : String) (sg : Signature) :
      linkorder_fundef (.External (.EF_external id sg)) (.Internal f)

instance Linker_fundef (F : Type u) : Linker (Fundef F) where
  link := link_fundef
  linkorder := linkorder_fundef
  linkorder_refl := linkorder_fundef.refl
  linkorder_trans := by
    intro x y z hxy hyz
    cases hxy with
    | refl _ => exact hyz
    | ext_int f id sg =>
        cases hyz with
        | refl _ => exact .ext_int f id sg
  link_linkorder := by
    intro x y z h
    cases x with
    | Internal f₁ =>
        cases y with
        | Internal f₂ => simp [link_fundef] at h
        | External ef₂ =>
            cases ef₂ <;> simp [link_fundef] at h
            next id sg =>
              cases h
              exact ⟨linkorder_fundef.refl _, .ext_int f₁ id sg⟩
    | External ef₁ =>
        cases y with
        | Internal f₂ =>
            cases ef₁ <;> simp [link_fundef] at h
            next id sg =>
              cases h
              exact ⟨linkorder_fundef.ext_int f₂ id sg, .refl _⟩
        | External ef₂ =>
            simp only [link_fundef] at h
            split at h
            · rename_i heq
              cases h
              subst ef₂
              exact ⟨linkorder_fundef.refl _, .refl _⟩
            · contradiction

/-- The trivial linker for unit-valued variable information. -/
instance Linker_unit : Linker Unit where
  link := fun _ _ => some ()
  linkorder := fun _ _ => True
  linkorder_refl := fun _ => trivial
  linkorder_trans := fun _ _ => trivial
  link_linkorder := fun _ => ⟨trivial, trivial⟩

/-! ### Linking variable initializers -/

/-- `Linking.init_class`. -/
inductive init_class : List InitData → Type where
  | extern : init_class []
  | common (sz : Int) : init_class [.Init_space sz]
  | definitive (il : List InitData) : init_class il

/-- `Linking.classify_init`. -/
def classify_init : (il : List InitData) → init_class il
  | [] => .extern
  | [.Init_space sz] => .common sz
  | il => .definitive il

/-- `Linking.link_varinit`. -/
def link_varinit (i₁ i₂ : List InitData) : Option (List InitData) :=
  match classify_init i₁, classify_init i₂ with
  | .extern, _ => some i₂
  | _, .extern => some i₁
  | .common sz₁, _ =>
      if sz₁ = init_data_list_size i₂ then some i₂ else none
  | _, .common sz₂ =>
      if sz₂ = init_data_list_size i₁ then some i₁ else none
  | _, _ => none

/-- `Linking.linkorder_varinit`. -/
inductive linkorder_varinit : List InitData → List InitData → Prop where
  | refl (il : List InitData) : linkorder_varinit il il
  | extern (il : List InitData) : linkorder_varinit [] il
  | common (sz : Int) (il : List InitData) : il ≠ [] →
      init_data_list_size il = sz →
      linkorder_varinit [.Init_space sz] il

private theorem linkorder_varinit_trans {x y z : List InitData}
    (hxy : linkorder_varinit x y) (hyz : linkorder_varinit y z) :
    linkorder_varinit x z := by
  cases hxy with
  | refl _ => exact hyz
  | extern _ => exact .extern _
  | common sz y hne hsize =>
      cases hyz with
      | refl _ => exact .common sz y hne hsize
      | extern z => exact absurd rfl hne
      | common sz' z hne' hsize' =>
          apply linkorder_varinit.common sz z hne'
          simp only [init_data_list_size, init_data_size, Int.max_def] at hsize
          have hznonneg := init_data_list_size_pos z
          omega

instance Linker_varinit : Linker (List InitData) where
  link := link_varinit
  linkorder := linkorder_varinit
  linkorder_refl := linkorder_varinit.refl
  linkorder_trans := linkorder_varinit_trans
  link_linkorder := by
    intro x y z h
    unfold link_varinit at h
    generalize hx : classify_init x = cx at h
    generalize hy : classify_init y = cy at h
    cases cx <;> cases cy
    all_goals simp only at h
    · cases h
      exact ⟨linkorder_varinit.refl [], .refl []⟩
    · cases h
      exact ⟨linkorder_varinit.extern _, .refl _⟩
    · cases h
      exact ⟨linkorder_varinit.extern _, .refl _⟩
    · cases h
      exact ⟨linkorder_varinit.refl _, .extern _⟩
    · split at h
      · rename_i heq
        cases h
        exact ⟨linkorder_varinit.common _ _ (by simp) heq.symm, .refl _⟩
      · contradiction
    · split at h
      · rename_i heq
        cases h
        exact ⟨linkorder_varinit.common _ _ (by
          intro hempty
          subst y
          simp [classify_init] at hy) heq.symm, .refl _⟩
      · contradiction
    · cases h
      exact ⟨linkorder_varinit.refl _, .extern _⟩
    · split at h
      · rename_i heq
        cases h
        exact ⟨linkorder_varinit.refl _,
          .common _ _ (by
            intro hempty
            subst x
            simp [classify_init] at hx) heq.symm⟩
      · contradiction
    · contradiction

/-! ### Linking global-variable definitions -/

/-- `Linking.link_vardef`. -/
def link_vardef {V : Type u} [Linker V]
    (v₁ v₂ : Globvar V) : Option (Globvar V) :=
  match link v₁.gvar_info v₂.gvar_info with
  | none => none
  | some info =>
      match link v₁.gvar_init v₂.gvar_init with
      | none => none
      | some inits =>
          if v₁.gvar_readonly = v₂.gvar_readonly ∧
              v₁.gvar_volatile = v₂.gvar_volatile then
            some ⟨info, inits, v₁.gvar_readonly, v₁.gvar_volatile⟩
          else none

/-- `Linking.linkorder_vardef`. -/
inductive linkorder_vardef {V : Type u} [Linker V] :
    Globvar V → Globvar V → Prop where
  | intro {info₁ info₂ init₁ init₂ ro vo} :
      linkorder info₁ info₂ → linkorder init₁ init₂ →
      linkorder_vardef
        { gvar_info := info₁, gvar_init := init₁,
          gvar_readonly := ro, gvar_volatile := vo }
        { gvar_info := info₂, gvar_init := init₂,
          gvar_readonly := ro, gvar_volatile := vo }

instance Linker_vardef (V : Type u) [Linker V] : Linker (Globvar V) where
  link := link_vardef
  linkorder := linkorder_vardef
  linkorder_refl := by
    rintro ⟨info, init, ro, vo⟩
    exact .intro (linkorder_refl info) (linkorder_refl init)
  linkorder_trans := by
    intro x y z hxy hyz
    cases hxy with
    | intro hi₁ hl₁ =>
        cases hyz with
        | intro hi₂ hl₂ =>
            exact .intro (linkorder_trans hi₁ hi₂)
              (linkorder_trans hl₁ hl₂)
  link_linkorder := by
    rintro ⟨info₁, init₁, ro₁, vo₁⟩ ⟨info₂, init₂, ro₂, vo₂⟩ z h
    simp only [link_vardef] at h
    cases hi : link info₁ info₂ with
    | none => simp [hi] at h
    | some info =>
        simp only [hi] at h
        cases hl : link init₁ init₂ with
        | none => simp [hl] at h
        | some init =>
            simp only [hl] at h
            by_cases hflags : ro₁ = ro₂ ∧ vo₁ = vo₂
            · simp only [if_pos hflags] at h
              cases h
              obtain ⟨rfl, rfl⟩ := hflags
              obtain ⟨hi₁, hi₂⟩ := link_linkorder hi
              obtain ⟨hl₁, hl₂⟩ := link_linkorder hl
              exact ⟨linkorder_vardef.intro hi₁ hl₁,
                linkorder_vardef.intro hi₂ hl₂⟩
            · simp [hflags] at h

/-- `Linking.link_def`. -/
def link_def {F V : Type u} [Linker F] [Linker V] :
    Globdef F V → Globdef F V → Option (Globdef F V)
  | .Gfun f₁, .Gfun f₂ => (link f₁ f₂).map .Gfun
  | .Gvar v₁, .Gvar v₂ => (link v₁ v₂).map .Gvar
  | _, _ => none

/-- `Linking.linkorder_def`. -/
inductive linkorder_def {F V : Type u} [Linker F] [Linker V] :
    Globdef F V → Globdef F V → Prop where
  | fun_def {f₁ f₂} : linkorder f₁ f₂ →
      linkorder_def (.Gfun f₁) (.Gfun f₂)
  | var_def {v₁ v₂} : linkorder v₁ v₂ →
      linkorder_def (.Gvar v₁) (.Gvar v₂)

instance Linker_def (F V : Type u) [Linker F] [Linker V] :
    Linker (Globdef F V) where
  link := link_def
  linkorder := linkorder_def
  linkorder_refl := by
    intro x
    cases x with
    | Gfun f => exact .fun_def (linkorder_refl f)
    | Gvar v => exact .var_def (linkorder_refl v)
  linkorder_trans := by
    intro x y z hxy hyz
    cases hxy with
    | fun_def h₁ =>
        cases hyz with
        | fun_def h₂ => exact .fun_def (linkorder_trans h₁ h₂)
    | var_def h₁ =>
        cases hyz with
        | var_def h₂ => exact .var_def (linkorder_trans h₁ h₂)
  link_linkorder := by
    intro x y z h
    cases x with
    | Gfun f₁ =>
        cases y with
        | Gvar v₂ => simp [link_def] at h
        | Gfun f₂ =>
            cases hl : link f₁ f₂ with
            | none => simp [link_def, hl] at h
            | some f =>
                simp [link_def, hl] at h
                subst z
                obtain ⟨h₁, h₂⟩ := link_linkorder hl
                exact ⟨linkorder_def.fun_def h₁, .fun_def h₂⟩
    | Gvar v₁ =>
        cases y with
        | Gfun f₂ => simp [link_def] at h
        | Gvar v₂ =>
            cases hl : link v₁ v₂ with
            | none => simp [link_def, hl] at h
            | some v =>
                simp [link_def, hl] at h
                subst z
                obtain ⟨h₁, h₂⟩ := link_linkorder hl
                exact ⟨linkorder_def.var_def h₁, .var_def h₂⟩

/-! ### Linking whole programs -/

section LINKER_PROG

variable {F V : Type u} [Linker F] [Linker V]

/-- `Linking.link_prog_check`: check the compatibility condition for one
    definition from the first compilation unit. -/
def link_prog_check (p₁ p₂ : Program F V) (id : Ident)
    (gd₁ : Globdef F V) : Bool :=
  match PTree.get id (prog_defmap p₂) with
  | none => true
  | some gd₂ =>
      decide (id ∈ p₁.prog_public) &&
        decide (id ∈ p₂.prog_public) &&
          (link gd₁ gd₂).isSome

/-- `Linking.link_prog_merge`: pointwise merge used by `PTree.combine`. -/
def link_prog_merge (o₁ o₂ : Option (Globdef F V)) :
    Option (Globdef F V) :=
  match o₁, o₂ with
  | none, _ => o₂
  | _, none => o₁
  | some gd₁, some gd₂ => link gd₁ gd₂

private theorem list_all_eq_true_of_mem {A : Type u} {f : A → Bool}
    {l : List A} (h : l.all f = true) {x : A} (hx : x ∈ l) :
    f x = true := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
      simp only [List.all_cons, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h.1
      · exact ih h.2 hx

private theorem list_all_eq_true_intro {A : Type u} {f : A → Bool}
    (l : List A) (h : ∀ x ∈ l, f x = true) : l.all f = true := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.all_cons, Bool.and_eq_true]
      exact ⟨h a (List.mem_cons_self),
        ih (fun x hx => h x (List.mem_cons_of_mem a hx))⟩

/-- `Linking.link_prog`: executable syntactic linking of two compilation
    units.  Its result uses the canonical element list of the combined
    definition tries, exactly as CompCert does. -/
def link_prog (p₁ p₂ : Program F V) : Option (Program F V) :=
  if p₁.prog_main = p₂.prog_main then
    if (PTree.elements (prog_defmap p₁)).all
        (fun ig => link_prog_check p₁ p₂ ig.1 ig.2) = true then
      some
        { prog_defs := PTree.elements
            (PTree.combine link_prog_merge (prog_defmap p₁) (prog_defmap p₂))
          prog_public := p₁.prog_public ++ p₂.prog_public
          prog_main := p₁.prog_main }
    else none
  else none

/-- `Linking.link_prog_inv`. -/
theorem link_prog_inv (p₁ p₂ p : Program F V)
    (hlink : link_prog p₁ p₂ = some p) :
    p₁.prog_main = p₂.prog_main ∧
      (∀ id gd₁ gd₂,
        PTree.get id (prog_defmap p₁) = some gd₁ →
        PTree.get id (prog_defmap p₂) = some gd₂ →
        id ∈ p₁.prog_public ∧ id ∈ p₂.prog_public ∧
          ∃ gd, link gd₁ gd₂ = some gd) ∧
      p =
        { prog_defs := PTree.elements
            (PTree.combine link_prog_merge (prog_defmap p₁) (prog_defmap p₂))
          prog_public := p₁.prog_public ++ p₂.prog_public
          prog_main := p₁.prog_main } := by
  unfold link_prog at hlink
  split at hlink
  · rename_i hmain
    split at hlink
    · rename_i hall
      have hp : p =
          { prog_defs := PTree.elements
              (PTree.combine link_prog_merge (prog_defmap p₁) (prog_defmap p₂))
            prog_public := p₁.prog_public ++ p₂.prog_public
            prog_main := p₁.prog_main } := by
        exact Option.some.inj hlink.symm
      refine ⟨hmain, ?_, hp⟩
      intro id gd₁ gd₂ hgd₁ hgd₂
      have hmem := PTree.elements_correct (prog_defmap p₁) id gd₁ hgd₁
      have hcheck := list_all_eq_true_of_mem hall hmem
      simp only [link_prog_check, hgd₂, Bool.and_eq_true,
        decide_eq_true_eq] at hcheck
      cases hgd : link gd₁ gd₂ with
      | none => simp [hgd] at hcheck
      | some gd =>
          exact ⟨hcheck.1.1, hcheck.1.2, gd, rfl⟩
    · contradiction
  · contradiction

/-- `Linking.link_prog_succeeds`. -/
theorem link_prog_succeeds (p₁ p₂ : Program F V)
    (hmain : p₁.prog_main = p₂.prog_main)
    (hdefs : ∀ id gd₁ gd₂,
      PTree.get id (prog_defmap p₁) = some gd₁ →
      PTree.get id (prog_defmap p₂) = some gd₂ →
      id ∈ p₁.prog_public ∧ id ∈ p₂.prog_public ∧
        link gd₁ gd₂ ≠ none) :
    link_prog p₁ p₂ =
      some
        { prog_defs := PTree.elements
            (PTree.combine link_prog_merge (prog_defmap p₁) (prog_defmap p₂))
          prog_public := p₁.prog_public ++ p₂.prog_public
          prog_main := p₁.prog_main } := by
  unfold link_prog
  rw [if_pos hmain]
  rw [if_pos]
  apply list_all_eq_true_intro
  rintro ⟨id, gd₁⟩ hmem
  have hgd₁ := PTree.elements_complete (prog_defmap p₁) id gd₁ hmem
  unfold link_prog_check
  cases hgd₂ : PTree.get id (prog_defmap p₂) with
  | none => rfl
  | some gd₂ =>
      obtain ⟨hpub₁, hpub₂, hsome⟩ := hdefs id gd₁ gd₂ hgd₁ hgd₂
      cases hl : link gd₁ gd₂ with
      | none => exact absurd hl hsome
      | some gd => simp [hpub₁, hpub₂, hl]

omit [Linker F] [Linker V] in
/-- Rebuilding a program from the canonical element list of a trie preserves
    its definition-map lookup. -/
theorem prog_defmap_elements (m : PTree.t (Globdef F V))
    (pub : List Ident) (main id : Ident) :
    PTree.get id
      (prog_defmap
        { prog_defs := PTree.elements m, prog_public := pub, prog_main := main }) =
      PTree.get id m :=
  PTree.of_list_elements m id

/-- Program inclusion induced by syntactic linking. -/
def linkorder_program (p₁ p₂ : Program F V) : Prop :=
  p₁.prog_main = p₂.prog_main ∧
    (∀ id, id ∈ p₁.prog_public → id ∈ p₂.prog_public) ∧
    ∀ id gd₁,
      PTree.get id (prog_defmap p₁) = some gd₁ →
      ∃ gd₂,
        PTree.get id (prog_defmap p₂) = some gd₂ ∧
          linkorder gd₁ gd₂ ∧
          (id ∉ p₂.prog_public → gd₂ = gd₁)

private theorem linkorder_program_refl (p : Program F V) :
    linkorder_program p p := by
  refine ⟨rfl, (fun _ h => h), ?_⟩
  intro id gd hgd
  exact ⟨gd, hgd, linkorder_refl gd, fun _ => rfl⟩

private theorem linkorder_program_trans {p₁ p₂ p₃ : Program F V}
    (h₁₂ : linkorder_program p₁ p₂)
    (h₂₃ : linkorder_program p₂ p₃) :
    linkorder_program p₁ p₃ := by
  obtain ⟨hmain₁₂, hpub₁₂, hdefs₁₂⟩ := h₁₂
  obtain ⟨hmain₂₃, hpub₂₃, hdefs₂₃⟩ := h₂₃
  refine ⟨hmain₁₂.trans hmain₂₃,
    (fun id h => hpub₂₃ id (hpub₁₂ id h)), ?_⟩
  intro id gd₁ hgd₁
  obtain ⟨gd₂, hgd₂, hlo₁₂, hstatic₁₂⟩ := hdefs₁₂ id gd₁ hgd₁
  obtain ⟨gd₃, hgd₃, hlo₂₃, hstatic₂₃⟩ := hdefs₂₃ id gd₂ hgd₂
  refine ⟨gd₃, hgd₃, linkorder_trans hlo₁₂ hlo₂₃, ?_⟩
  intro hnotpub₃
  rw [hstatic₂₃ hnotpub₃]
  apply hstatic₁₂
  intro hpub₂
  exact hnotpub₃ (hpub₂₃ id hpub₂)

private theorem link_prog_linkorder {p₁ p₂ p : Program F V}
    (hl : link_prog p₁ p₂ = some p) :
    linkorder_program p₁ p ∧ linkorder_program p₂ p := by
  obtain ⟨hmain, hcompat, rfl⟩ := link_prog_inv p₁ p₂ p hl
  constructor
  · refine ⟨rfl, (fun id h => List.mem_append.mpr (Or.inl h)), ?_⟩
    intro id gd₁ hgd₁
    rw [prog_defmap_elements,
      PTree.gcombine link_prog_merge (by rfl), hgd₁]
    cases hgd₂ : PTree.get id (prog_defmap p₂) with
    | none =>
        exact ⟨gd₁, rfl, linkorder_refl gd₁, fun _ => rfl⟩
    | some gd₂ =>
        obtain ⟨hpub₁, _, gd, hgd⟩ := hcompat id gd₁ gd₂ hgd₁ hgd₂
        simp only [link_prog_merge]
        rw [hgd]
        obtain ⟨hlo₁, _⟩ := link_linkorder hgd
        refine ⟨gd, rfl, hlo₁, ?_⟩
        intro hnotpub
        exact False.elim (hnotpub (List.mem_append.mpr (Or.inl hpub₁)))
  · refine ⟨hmain.symm, (fun id h => List.mem_append.mpr (Or.inr h)), ?_⟩
    intro id gd₂ hgd₂
    rw [prog_defmap_elements,
      PTree.gcombine link_prog_merge (by rfl), hgd₂]
    cases hgd₁ : PTree.get id (prog_defmap p₁) with
    | none =>
        exact ⟨gd₂, rfl, linkorder_refl gd₂, fun _ => rfl⟩
    | some gd₁ =>
        obtain ⟨_, hpub₂, gd, hgd⟩ := hcompat id gd₁ gd₂ hgd₁ hgd₂
        simp only [link_prog_merge]
        rw [hgd]
        obtain ⟨_, hlo₂⟩ := link_linkorder hgd
        refine ⟨gd, rfl, hlo₂, ?_⟩
        intro hnotpub
        exact False.elim (hnotpub (List.mem_append.mpr (Or.inr hpub₂)))

/-- `Linking.Linker_prog`. -/
instance Linker_prog (F V : Type u) [Linker F] [Linker V] :
    Linker (Program F V) where
  link := link_prog
  linkorder := linkorder_program
  linkorder_refl := linkorder_program_refl
  linkorder_trans := linkorder_program_trans
  link_linkorder := link_prog_linkorder

/-- `Linking.prog_defmap_linkorder`. -/
theorem prog_defmap_linkorder (p₁ p₂ : Program F V) (id : Ident)
    (gd₁ : Globdef F V) (horder : linkorder p₁ p₂)
    (hgd₁ : PTree.get id (prog_defmap p₁) = some gd₁) :
    ∃ gd₂, PTree.get id (prog_defmap p₂) = some gd₂ ∧
      linkorder gd₁ gd₂ := by
  obtain ⟨_, _, hdefs⟩ := horder
  obtain ⟨gd₂, hgd₂, hlo, _⟩ := hdefs id gd₁ hgd₁
  exact ⟨gd₂, hgd₂, hlo⟩

end LINKER_PROG

/-! ## Relational presentation of program transformations -/

section MATCH_PROGRAM_GENERIC

variable {C F₁ V₁ F₂ V₂ : Type u} [Linker C]
variable (match_fundef : C → F₁ → F₂ → Prop)
variable (match_varinfo : V₁ → V₂ → Prop)

/-- `Linking.match_globvar`: transformed variables keep their initialization
    data and flags, while their language-specific information is related. -/
inductive match_globvar : Globvar V₁ → Globvar V₂ → Prop where
  | intro {i₁ i₂ init ro vo} : match_varinfo i₁ i₂ →
      match_globvar
        { gvar_info := i₁, gvar_init := init,
          gvar_readonly := ro, gvar_volatile := vo }
        { gvar_info := i₂, gvar_init := init,
          gvar_readonly := ro, gvar_volatile := vo }

/-- `Linking.match_globdef`: transformed global definitions, parameterized
    by the compilation-unit context used for function transformations. -/
inductive match_globdef (ctx : C) :
    Globdef F₁ V₁ → Globdef F₂ V₂ → Prop where
  | fun_def {ctx' f₁ f₂} : linkorder ctx' ctx → match_fundef ctx' f₁ f₂ →
      match_globdef ctx (.Gfun f₁) (.Gfun f₂)
  | var_def {v₁ v₂} : match_globvar match_varinfo v₁ v₂ →
      match_globdef ctx (.Gvar v₁) (.Gvar v₂)

/-- `Linking.match_ident_globdef`. -/
def match_ident_globdef (ctx : C)
    (ig₁ : Ident × Globdef F₁ V₁) (ig₂ : Ident × Globdef F₂ V₂) : Prop :=
  ig₁.1 = ig₂.1 ∧ match_globdef match_fundef match_varinfo ctx ig₁.2 ig₂.2

/-- `Linking.match_program_gen`: definitions are pointwise related and the
    entry point and public-symbol list are unchanged. -/
def match_program_gen (ctx : C) (p₁ : Program F₁ V₁) (p₂ : Program F₂ V₂) : Prop :=
  ListForall2 (match_ident_globdef match_fundef match_varinfo ctx)
      p₁.prog_defs p₂.prog_defs ∧
    p₂.prog_main = p₁.prog_main ∧
    p₂.prog_public = p₁.prog_public

private def ptree_rel {A B : Type u} (R : A → B → Prop)
    (m₁ : PTree.t A) (m₂ : PTree.t B) : Prop :=
  ∀ id, OptionRel R (PTree.get id m₁) (PTree.get id m₂)

private theorem ptree_rel_empty {A B : Type u} (R : A → B → Prop) :
    ptree_rel R (PTree.empty A) (PTree.empty B) := by
  intro _
  exact .none

private theorem ptree_rel_set {A B : Type u} {R : A → B → Prop}
    {m₁ : PTree.t A} {m₂ : PTree.t B} (hm : ptree_rel R m₁ m₂)
    {id₁ id₂ : Ident} {a : A} {b : B} (hid : id₁ = id₂)
    (hab : R a b) :
    ptree_rel R (PTree.set id₁ a m₁) (PTree.set id₂ b m₂) := by
  subst id₂
  intro id
  by_cases heq : id = id₁
  · subst id
    rw [PTree.gss, PTree.gss]
    exact .some hab
  · rw [PTree.gso id id₁ a m₁ heq,
      PTree.gso id id₁ b m₂ heq]
    exact hm id

private theorem ptree_foldl_related {A B : Type u} {R : A → B → Prop}
    {l₁ : List (Ident × A)} {l₂ : List (Ident × B)}
    (hl : ListForall2 (fun p q => p.1 = q.1 ∧ R p.2 q.2) l₁ l₂) :
    ∀ {m₁ : PTree.t A} {m₂ : PTree.t B}, ptree_rel R m₁ m₂ →
      ptree_rel R
        (l₁.foldl (fun m kv => PTree.set kv.1 kv.2 m) m₁)
        (l₂.foldl (fun m kv => PTree.set kv.1 kv.2 m) m₂) := by
  induction hl with
  | nil => exact fun hm => hm
  | cons hp _ ih =>
      intro m₁ m₂ hm
      simp only [List.foldl_cons]
      exact ih (ptree_rel_set hm hp.1 hp.2)

private theorem ptree_of_list_related {A B : Type u} {R : A → B → Prop}
    {l₁ : List (Ident × A)} {l₂ : List (Ident × B)}
    (hl : ListForall2 (fun p q => p.1 = q.1 ∧ R p.2 q.2) l₁ l₂) :
    ∀ id, OptionRel R (PTree.get id (PTree.of_list l₁))
      (PTree.get id (PTree.of_list l₂)) := by
  exact ptree_foldl_related hl (ptree_rel_empty R)

/-- `Linking.match_program_defmap`: pointwise matching of program lists
    induces pointwise matching of their definition tries. -/
theorem match_program_defmap {ctx : C} {p₁ : Program F₁ V₁}
    {p₂ : Program F₂ V₂}
    (h : match_program_gen match_fundef match_varinfo ctx p₁ p₂)
    (id : Ident) :
    OptionRel (match_globdef match_fundef match_varinfo ctx)
      (PTree.get id (prog_defmap p₁)) (PTree.get id (prog_defmap p₂)) := by
  apply ptree_of_list_related
  exact h.1

theorem match_program_gen_main {ctx : C} {p₁ : Program F₁ V₁}
    {p₂ : Program F₂ V₂}
    (h : match_program_gen match_fundef match_varinfo ctx p₁ p₂) :
    p₂.prog_main = p₁.prog_main := h.2.1

theorem match_program_public {ctx : C} {p₁ : Program F₁ V₁}
    {p₂ : Program F₂ V₂}
    (h : match_program_gen match_fundef match_varinfo ctx p₁ p₂) :
    p₂.prog_public = p₁.prog_public := h.2.2

end MATCH_PROGRAM_GENERIC

/-! The common special case uses the source program itself as the context.
    The concrete `Linker (Program F V)` instance is part of the subsequent
    executable-linking slice. -/

def match_program {F₁ V₁ F₂ V₂ : Type u} [Linker (Program F₁ V₁)]
    (match_fundef : Program F₁ V₁ → F₁ → F₂ → Prop)
    (match_varinfo : V₁ → V₂ → Prop)
    (p₁ : Program F₁ V₁) (p₂ : Program F₂ V₂) : Prop :=
  match_program_gen match_fundef match_varinfo p₁ p₁ p₂

theorem match_program_main {F₁ V₁ F₂ V₂ : Type u}
    [Linker (Program F₁ V₁)]
    {match_fundef : Program F₁ V₁ → F₁ → F₂ → Prop}
    {match_varinfo : V₁ → V₂ → Prop}
    {p₁ : Program F₁ V₁} {p₂ : Program F₂ V₂}
    (h : match_program match_fundef match_varinfo p₁ p₂) :
    p₂.prog_main = p₁.prog_main := h.2.1

/-! ## Program transformations induce program matching -/

private theorem transf_globdefs_match
    {C F₁ V₁ F₂ V₂ : Type u} [Linker C]
    (match_fundef : C → F₁ → F₂ → Prop)
    (match_varinfo : V₁ → V₂ → Prop)
    (transf_fun : Ident → F₁ → Res F₂)
    (transf_var : Ident → V₁ → Res V₂)
    (ctx : C)
    (hfun : ∀ id f tf, transf_fun id f = .ok tf →
      match_fundef ctx f tf)
    (hvar : ∀ id v tv, transf_var id v = .ok tv →
      match_varinfo v tv) :
    ∀ {l tl}, transf_globdefs transf_fun transf_var l = .ok tl →
      ListForall2 (match_ident_globdef match_fundef match_varinfo ctx) l tl := by
  intro l
  induction l with
  | nil =>
      intro tl h
      simp only [transf_globdefs] at h
      cases h
      exact .nil
  | cons ig l ih =>
      obtain ⟨id, gd⟩ := ig
      cases gd with
      | Gfun f =>
          intro tl h
          simp only [transf_globdefs] at h
          cases hf : transf_fun id f with
          | error msg => simp [hf] at h
          | ok tf =>
              simp only [hf] at h
              obtain ⟨tl', htl', hret⟩ := Res.bind_inversion h
              cases hret
              exact .cons
                ⟨rfl, match_globdef.fun_def (linkorder_refl ctx)
                  (hfun id f tf hf)⟩
                (ih htl')
      | Gvar v =>
          intro tl h
          obtain ⟨info, init, ro, vo⟩ := v
          simp only [transf_globdefs, transf_globvar] at h
          cases hv : transf_var id info with
          | error msg => simp [hv] at h
          | ok tinfo =>
              simp only [hv] at h
              obtain ⟨tl', htl', hret⟩ := Res.bind_inversion h
              cases hret
              exact .cons
                ⟨rfl, match_globdef.var_def
                  (match_globvar.intro (hvar id info tinfo hv))⟩
                (ih htl')

/-- `Linking.match_transform_partial_program2`. -/
theorem match_transform_partial_program2
    {C F₁ V₁ F₂ V₂ : Type u} [Linker C]
    (match_fundef : C → F₁ → F₂ → Prop)
    (match_varinfo : V₁ → V₂ → Prop)
    (transf_fun : Ident → F₁ → Res F₂)
    (transf_var : Ident → V₁ → Res V₂)
    (ctx : C) (p : Program F₁ V₁) (tp : Program F₂ V₂)
    (htrans : transform_partial_program2 transf_fun transf_var p = .ok tp)
    (hfun : ∀ id f tf, transf_fun id f = .ok tf →
      match_fundef ctx f tf)
    (hvar : ∀ id v tv, transf_var id v = .ok tv →
      match_varinfo v tv) :
    match_program_gen match_fundef match_varinfo ctx p tp := by
  unfold transform_partial_program2 at htrans
  cases hg : transf_globdefs transf_fun transf_var p.prog_defs with
  | error msg => simp [hg] at htrans
  | ok defs =>
      simp only [hg] at htrans
      cases htrans
      exact ⟨transf_globdefs_match match_fundef match_varinfo transf_fun
        transf_var ctx hfun hvar hg, rfl, rfl⟩

/-- `Linking.match_transform_partial_program_contextual`. -/
theorem match_transform_partial_program_contextual
    {A B V : Type u} [Linker A] [Linker V]
    (match_fundef : Program A V → A → B → Prop)
    (transf_fun : A → Res B) (p : Program A V) (tp : Program B V)
    (htrans : transform_partial_program transf_fun p = .ok tp)
    (hfun : ∀ f tf, transf_fun f = .ok tf → match_fundef p f tf) :
    match_program match_fundef Eq p tp := by
  apply match_transform_partial_program2 match_fundef Eq
    (fun _ f => transf_fun f) (fun _ v => .ok v) p p tp htrans
  · intro id f tf h
    exact hfun f tf h
  · intro id v tv h
    cases h
    rfl

/-- `Linking.match_transform_program_contextual`. -/
theorem match_transform_program_contextual
    {A B V : Type u} [Linker A] [Linker V]
    (match_fundef : Program A V → A → B → Prop)
    (transf_fun : A → B) (p : Program A V)
    (hfun : ∀ f, match_fundef p f (transf_fun f)) :
    match_program match_fundef Eq p (transform_program transf_fun p) := by
  apply match_transform_partial_program_contextual match_fundef
    (fun f => .ok (transf_fun f)) p (transform_program transf_fun p)
    (transform_program_partial_program transf_fun p)
  intro f tf h
  cases h
  exact hfun f

/-- `Linking.match_transform_partial_program`. -/
theorem match_transform_partial_program
    {A B V : Type u} [Linker A] [Linker V]
    (transf_fun : A → Res B) (p : Program A V) (tp : Program B V)
    (htrans : transform_partial_program transf_fun p = .ok tp) :
    match_program (fun _ f tf => transf_fun f = .ok tf) Eq p tp := by
  apply match_transform_partial_program_contextual
    (fun _ f tf => transf_fun f = .ok tf) transf_fun p tp htrans
  intro f tf h
  exact h

/-- `Linking.match_transform_program`. -/
theorem match_transform_program
    {A B V : Type u} [Linker A] [Linker V]
    (transf : A → B) (p : Program A V) :
    match_program (fun _ f tf => tf = transf f) Eq p
      (transform_program transf p) := by
  apply match_transform_program_contextual (fun _ f tf => tf = transf f)
  intro f
  rfl

/-! ## Commutation between linking and program transformations -/

section LINK_MATCH_PROGRAM

variable {C F₁ V₁ F₂ V₂ : Type u}
variable [Linker C] [Linker F₁] [Linker V₁] [Linker F₂] [Linker V₂]
variable (match_fundef : C → F₁ → F₂ → Prop)
variable (match_varinfo : V₁ → V₂ → Prop)

variable (link_match_fundef :
  ∀ ctx₁ ctx₂ f₁ tf₁ f₂ tf₂ f,
    link f₁ f₂ = some f →
    match_fundef ctx₁ f₁ tf₁ → match_fundef ctx₂ f₂ tf₂ →
    ∃ tf, link tf₁ tf₂ = some tf ∧
      (match_fundef ctx₁ f tf ∨ match_fundef ctx₂ f tf))

variable (link_match_varinfo :
  ∀ v₁ tv₁ v₂ tv₂ v,
    link v₁ v₂ = some v →
    match_varinfo v₁ tv₁ → match_varinfo v₂ tv₂ →
    ∃ tv, link tv₁ tv₂ = some tv ∧ match_varinfo v tv)

include link_match_varinfo in
/-- `Linking.link_match_globvar`. -/
theorem link_match_globvar {v₁ tv₁ v₂ tv₂ v}
    (hl : link v₁ v₂ = some v)
    (hm₁ : match_globvar match_varinfo v₁ tv₁)
    (hm₂ : match_globvar match_varinfo v₂ tv₂) :
    ∃ tv, link tv₁ tv₂ = some tv ∧
      match_globvar match_varinfo v tv := by
  cases hm₁ with
  | @intro i₁ ti₁ init₁ ro₁ vo₁ hinfo₁ =>
    cases hm₂ with
    | @intro i₂ ti₂ init₂ ro₂ vo₂ hinfo₂ =>
      change link_vardef
        { gvar_info := i₁, gvar_init := init₁,
          gvar_readonly := ro₁, gvar_volatile := vo₁ }
        { gvar_info := i₂, gvar_init := init₂,
          gvar_readonly := ro₂, gvar_volatile := vo₂ } = some v at hl
      simp only [link_vardef] at hl
      cases hi : link i₁ i₂ with
      | none => simp [hi] at hl
      | some i =>
        simp only [hi] at hl
        cases hinit : link init₁ init₂ with
        | none => simp [hinit] at hl
        | some init =>
          simp only [hinit] at hl
          by_cases hflags : ro₁ = ro₂ ∧ vo₁ = vo₂
          · simp only [if_pos hflags] at hl
            cases hl
            obtain ⟨rfl, rfl⟩ := hflags
            obtain ⟨tinfo, htinfo, hmatch⟩ :=
              link_match_varinfo i₁ ti₁ i₂ ti₂ i hi hinfo₁ hinfo₂
            let tv : Globvar V₂ :=
              { gvar_info := tinfo
                gvar_init := init
                gvar_readonly := ro₁
                gvar_volatile := vo₁ }
            refine ⟨tv, ?_, ?_⟩
            · change link_vardef _ _ = some _
              simp [tv, link_vardef, htinfo, hinit]
            · exact match_globvar.intro hmatch
          · rw [if_neg hflags] at hl
            contradiction

include link_match_fundef link_match_varinfo in
/-- `Linking.link_match_globdef`. -/
theorem link_match_globdef {ctx₁ ctx₂ ctx : C}
    {g₁ tg₁ g₂ tg₂ g}
    (hctx₁ : linkorder ctx₁ ctx) (hctx₂ : linkorder ctx₂ ctx)
    (hl : link g₁ g₂ = some g)
    (hm₁ : match_globdef match_fundef match_varinfo ctx₁ g₁ tg₁)
    (hm₂ : match_globdef match_fundef match_varinfo ctx₂ g₂ tg₂) :
    ∃ tg, link tg₁ tg₂ = some tg ∧
      match_globdef match_fundef match_varinfo ctx g tg := by
  cases hm₁ with
  | @fun_def ctx₁' f₁ tf₁ hlo₁ hmf₁ =>
    cases hm₂ with
    | @fun_def ctx₂' f₂ tf₂ hlo₂ hmf₂ =>
      change link_def (.Gfun f₁) (.Gfun f₂) = some g at hl
      simp only [link_def] at hl
      cases hf : link f₁ f₂ with
      | none => simp [hf] at hl
      | some f =>
        simp [hf] at hl
        subst g
        obtain ⟨tf, htf, hmatch | hmatch⟩ :=
          link_match_fundef ctx₁' ctx₂' f₁ tf₁ f₂ tf₂ f
            hf hmf₁ hmf₂
        · refine ⟨.Gfun tf, ?_, match_globdef.fun_def
              (linkorder_trans hlo₁ hctx₁) hmatch⟩
          change link_def (.Gfun tf₁) (.Gfun tf₂) = some (.Gfun tf)
          simp [link_def, htf]
        · refine ⟨.Gfun tf, ?_, match_globdef.fun_def
              (linkorder_trans hlo₂ hctx₂) hmatch⟩
          change link_def (.Gfun tf₁) (.Gfun tf₂) = some (.Gfun tf)
          simp [link_def, htf]
    | @var_def v₂ tv₂ hmvar₂ =>
      change link_def (.Gfun f₁) (.Gvar v₂) = some g at hl
      simp [link_def] at hl
  | @var_def v₁ tv₁ hmvar₁ =>
    cases hm₂ with
    | @fun_def ctx₂' f₂ tf₂ hlo₂ hmf₂ =>
      change link_def (.Gvar v₁) (.Gfun f₂) = some g at hl
      simp [link_def] at hl
    | @var_def v₂ tv₂ hmvar₂ =>
      change link_def (.Gvar v₁) (.Gvar v₂) = some g at hl
      simp only [link_def] at hl
      cases hv : link v₁ v₂ with
      | none => simp [hv] at hl
      | some v =>
        simp [hv] at hl
        subst g
        obtain ⟨tv, htv, hmvar⟩ :=
          link_match_globvar match_varinfo link_match_varinfo hv hmvar₁ hmvar₂
        refine ⟨.Gvar tv, ?_, match_globdef.var_def hmvar⟩
        change link_def (.Gvar tv₁) (.Gvar tv₂) = some (.Gvar tv)
        simp [link_def, htv]

omit [Linker F₁] [Linker V₁] [Linker F₂] [Linker V₂] in
/-- `Linking.match_globdef_linkorder`. -/
theorem match_globdef_linkorder {ctx ctx' : C} {g tg}
    (hm : match_globdef match_fundef match_varinfo ctx g tg)
    (hlo : linkorder ctx ctx') :
    match_globdef match_fundef match_varinfo ctx' g tg := by
  cases hm with
  | fun_def hctx hmf =>
      exact .fun_def (linkorder_trans hctx hlo) hmf
  | var_def hmv => exact .var_def hmv

private theorem optionRel_some_right {A B : Type u} {R : A → B → Prop}
    {oa : Option A} {b : B} (h : OptionRel R oa (some b)) :
    ∃ a, oa = some a ∧ R a b := by
  cases h with
  | some hr => exact ⟨_, rfl, hr⟩

private theorem option_link_prog_merge_match
    {ctx₁ ctx₂ ctx : C}
    (hctx₁ : linkorder ctx₁ ctx) (hctx₂ : linkorder ctx₂ ctx)
    {o₁ : Option (Globdef F₁ V₁)} {to₁ : Option (Globdef F₂ V₂)}
    {o₂ : Option (Globdef F₁ V₁)} {to₂ : Option (Globdef F₂ V₂)}
    (hm₁ : OptionRel (match_globdef match_fundef match_varinfo ctx₁) o₁ to₁)
    (hm₂ : OptionRel (match_globdef match_fundef match_varinfo ctx₂) o₂ to₂)
    (hboth : ∀ {g₁ tg₁ g₂ tg₂},
      o₁ = some g₁ → to₁ = some tg₁ →
      o₂ = some g₂ → to₂ = some tg₂ →
      match_globdef match_fundef match_varinfo ctx₁ g₁ tg₁ →
      match_globdef match_fundef match_varinfo ctx₂ g₂ tg₂ →
      ∃ g tg, link g₁ g₂ = some g ∧ link tg₁ tg₂ = some tg ∧
        match_globdef match_fundef match_varinfo ctx g tg) :
    OptionRel (match_globdef match_fundef match_varinfo ctx)
      (link_prog_merge o₁ o₂) (link_prog_merge to₁ to₂) := by
  cases hm₁ with
  | none =>
    cases hm₂ with
    | none => exact .none
    | some hm₂ =>
        exact .some
          (match_globdef_linkorder match_fundef match_varinfo hm₂ hctx₂)
  | some hm₁ =>
    cases hm₂ with
    | none =>
        exact .some
          (match_globdef_linkorder match_fundef match_varinfo hm₁ hctx₁)
    | some hm₂ =>
        obtain ⟨g, tg, hg, htg, hm⟩ :=
          hboth rfl rfl rfl rfl hm₁ hm₂
        simp only [link_prog_merge, hg, htg]
        exact .some hm

include link_match_fundef link_match_varinfo in
/-- `Linking.link_match_program`: linking commutes with a relational program
    transformation whenever function and variable linking commute with their
    respective matching relations. -/
theorem link_match_program {ctx₁ ctx₂ ctx : C}
    {p₁ p₂ : Program F₁ V₁} {tp₁ tp₂ : Program F₂ V₂}
    {p : Program F₁ V₁}
    (hlink : link p₁ p₂ = some p)
    (hmatch₁ : match_program_gen match_fundef match_varinfo ctx₁ p₁ tp₁)
    (hmatch₂ : match_program_gen match_fundef match_varinfo ctx₂ p₂ tp₂)
    (hctx₁ : linkorder ctx₁ ctx) (hctx₂ : linkorder ctx₂ ctx) :
    ∃ tp, link tp₁ tp₂ = some tp ∧
      match_program_gen match_fundef match_varinfo ctx p tp := by
  change link_prog p₁ p₂ = some p at hlink
  obtain ⟨hmain, hcompat, hp⟩ := link_prog_inv p₁ p₂ p hlink
  subst p
  let tp : Program F₂ V₂ :=
    { prog_defs := PTree.elements
        (PTree.combine link_prog_merge (prog_defmap tp₁) (prog_defmap tp₂))
      prog_public := tp₁.prog_public ++ tp₂.prog_public
      prog_main := tp₁.prog_main }
  have htarget : link_prog tp₁ tp₂ = some tp := by
    apply link_prog_succeeds
    · calc
        tp₁.prog_main = p₁.prog_main := hmatch₁.2.1
        _ = p₂.prog_main := hmain
        _ = tp₂.prog_main := hmatch₂.2.1.symm
    · intro id tg₁ tg₂ htg₁ htg₂
      have hm₁ := match_program_defmap match_fundef match_varinfo hmatch₁ id
      have hm₂ := match_program_defmap match_fundef match_varinfo hmatch₂ id
      rw [htg₁] at hm₁
      rw [htg₂] at hm₂
      obtain ⟨g₁, hg₁, hmg₁⟩ := optionRel_some_right hm₁
      obtain ⟨g₂, hg₂, hmg₂⟩ := optionRel_some_right hm₂
      obtain ⟨hpub₁, hpub₂, g, hg⟩ := hcompat id g₁ g₂ hg₁ hg₂
      obtain ⟨tg, htg, _⟩ :=
        link_match_globdef match_fundef match_varinfo link_match_fundef
          link_match_varinfo hctx₁ hctx₂ hg hmg₁ hmg₂
      refine ⟨?_, ?_, ?_⟩
      · rwa [hmatch₁.2.2]
      · rwa [hmatch₂.2.2]
      · intro hn
        rw [htg] at hn
        contradiction
  refine ⟨tp, ?_, ?_⟩
  · change link_prog tp₁ tp₂ = some tp
    exact htarget
  · refine ⟨?_, ?_, ?_⟩
    · dsimp only [tp]
      apply PTree.elements_canonical_order'
      intro id
      rw [PTree.gcombine link_prog_merge (by rfl),
        PTree.gcombine link_prog_merge (by rfl)]
      have hm₁ := match_program_defmap match_fundef match_varinfo hmatch₁ id
      have hm₂ := match_program_defmap match_fundef match_varinfo hmatch₂ id
      apply option_link_prog_merge_match match_fundef match_varinfo hctx₁ hctx₂
        hm₁ hm₂
      intro g₁ tg₁ g₂ tg₂ hg₁ htg₁ hg₂ htg₂ hmg₁ hmg₂
      obtain ⟨_, _, g, hg⟩ := hcompat id g₁ g₂ hg₁ hg₂
      obtain ⟨tg, htg, hmg⟩ :=
        link_match_globdef match_fundef match_varinfo link_match_fundef
          link_match_varinfo hctx₁ hctx₂ hg hmg₁ hmg₂
      exact ⟨g, tg, hg, htg, hmg⟩
    · exact hmatch₁.2.1
    · dsimp only [tp]
      rw [hmatch₁.2.2, hmatch₂.2.2]

end LINK_MATCH_PROGRAM

/-! ## Transformations that commute with linking -/

/-- `Linking.TransfLink`: a relational transformation that commutes with
    binary syntactic linking. -/
class TransfLink {A B : Type u} [Linker A] [Linker B]
    (transf : A → B → Prop) : Prop where
  transf_link : ∀ {p₁ p₂ : A} {tp₁ tp₂ : B} {p : A},
    link p₁ p₂ = some p →
    transf p₁ tp₁ → transf p₂ tp₂ →
    ∃ tp, link tp₁ tp₂ = some tp ∧ transf p tp

/-- Unqualified projection corresponding to CompCert's `transf_link`. -/
theorem transf_link {A B : Type u} [Linker A] [Linker B]
    {transf : A → B → Prop} [TransfLink transf]
    {p₁ p₂ : A} {tp₁ tp₂ : B} {p : A}
    (hl : link p₁ p₂ = some p)
    (hm₁ : transf p₁ tp₁) (hm₂ : transf p₂ tp₂) :
    ∃ tp, link tp₁ tp₂ = some tp ∧ transf p tp :=
  TransfLink.transf_link hl hm₁ hm₂

/-- `Linking.link_transf_partial_fundef`. -/
theorem link_transf_partial_fundef
    {A B : Type u} (tr₁ tr₂ : A → Res B)
    {f₁ f₂ : Fundef A} {tf₁ tf₂ : Fundef B} {f : Fundef A}
    (hl : link f₁ f₂ = some f)
    (ht₁ : transf_partial_fundef tr₁ f₁ = .ok tf₁)
    (ht₂ : transf_partial_fundef tr₂ f₂ = .ok tf₂) :
    ∃ tf, link tf₁ tf₂ = some tf ∧
      (transf_partial_fundef tr₁ f = .ok tf ∨
       transf_partial_fundef tr₂ f = .ok tf) := by
  change link_fundef f₁ f₂ = some f at hl
  cases f₁ with
  | Internal a₁ =>
    cases htr₁ : tr₁ a₁ with
    | error msg => simp [transf_partial_fundef, htr₁] at ht₁
    | ok b₁ =>
      simp [transf_partial_fundef, htr₁] at ht₁
      subst tf₁
      cases f₂ with
      | Internal a₂ => simp [link_fundef] at hl
      | External ef₂ =>
        simp [transf_partial_fundef] at ht₂
        subst tf₂
        cases ef₂ with
        | EF_external name sg =>
          simp [link_fundef] at hl
          subst f
          exact ⟨.Internal b₁, rfl,
            Or.inl (by simp [transf_partial_fundef, htr₁])⟩
        | EF_builtin name sg => simp [link_fundef] at hl
        | EF_runtime name sg => simp [link_fundef] at hl
        | EF_vload chunk => simp [link_fundef] at hl
        | EF_vstore chunk => simp [link_fundef] at hl
        | EF_malloc => simp [link_fundef] at hl
        | EF_free => simp [link_fundef] at hl
        | EF_memcpy sz al => simp [link_fundef] at hl
        | EF_annot kind text targs => simp [link_fundef] at hl
        | EF_annot_val kind text targ => simp [link_fundef] at hl
        | EF_inline_asm text sg clobbers => simp [link_fundef] at hl
        | EF_debug kind text targs => simp [link_fundef] at hl
  | External ef₁ =>
    simp [transf_partial_fundef] at ht₁
    subst tf₁
    cases f₂ with
    | Internal a₂ =>
      cases htr₂ : tr₂ a₂ with
      | error msg => simp [transf_partial_fundef, htr₂] at ht₂
      | ok b₂ =>
        simp [transf_partial_fundef, htr₂] at ht₂
        subst tf₂
        cases ef₁ with
        | EF_external name sg =>
          simp [link_fundef] at hl
          subst f
          exact ⟨.Internal b₂, rfl,
            Or.inr (by simp [transf_partial_fundef, htr₂])⟩
        | EF_builtin name sg => simp [link_fundef] at hl
        | EF_runtime name sg => simp [link_fundef] at hl
        | EF_vload chunk => simp [link_fundef] at hl
        | EF_vstore chunk => simp [link_fundef] at hl
        | EF_malloc => simp [link_fundef] at hl
        | EF_free => simp [link_fundef] at hl
        | EF_memcpy sz al => simp [link_fundef] at hl
        | EF_annot kind text targs => simp [link_fundef] at hl
        | EF_annot_val kind text targ => simp [link_fundef] at hl
        | EF_inline_asm text sg clobbers => simp [link_fundef] at hl
        | EF_debug kind text targs => simp [link_fundef] at hl
    | External ef₂ =>
      simp [transf_partial_fundef] at ht₂
      subst tf₂
      simp only [link_fundef] at hl
      split at hl
      · rename_i heq
        cases hl
        subst ef₂
        refine ⟨.External ef₁, ?_,
          Or.inl (by simp [transf_partial_fundef])⟩
        change link_fundef (.External ef₁) (.External ef₁) =
          some (.External ef₁)
        simp [link_fundef]
      · contradiction

/-- `Linking.TransfPartialContextualLink`. -/
instance TransfPartialContextualLink
    {A B C V : Type u} [Linker V]
    (tr_fun : C → A → Res B)
    (ctx_for : Program (Fundef A) V → C) :
    TransfLink
      (fun (p₁ : Program (Fundef A) V) (p₂ : Program (Fundef B) V) =>
        match_program
          (fun cu f tf =>
            transf_partial_fundef (tr_fun (ctx_for cu)) f = .ok tf)
          Eq p₁ p₂) where
  transf_link := by
    intro p₁ p₂ tp₁ tp₂ p hl hm₁ hm₂
    obtain ⟨hlo₁, hlo₂⟩ := link_linkorder hl
    apply link_match_program
      (match_fundef := fun cu f tf =>
        transf_partial_fundef (tr_fun (ctx_for cu)) f = .ok tf)
      (match_varinfo := Eq)
      (link_match_fundef := by
        intro ctx₁ ctx₂ f₁ tf₁ f₂ tf₂ f hlf htf₁ htf₂
        exact link_transf_partial_fundef
          (tr_fun (ctx_for ctx₁)) (tr_fun (ctx_for ctx₂)) hlf htf₁ htf₂)
      (link_match_varinfo := by
        intro v₁ tv₁ v₂ tv₂ v hlv hv₁ hv₂
        subst tv₁
        subst tv₂
        exact ⟨v, hlv, rfl⟩)
      hl hm₁ hm₂ hlo₁ hlo₂

/-- `Linking.TransfPartialContextualLink2`. -/
instance TransfPartialContextualLink2
    {A B C D V : Type u} [Linker V]
    (tr_fun : C → D → A → Res B)
    (ctx₁_for : Program (Fundef A) V → C)
    (ctx₂_for : Program (Fundef A) V → D) :
    TransfLink
      (fun (p₁ : Program (Fundef A) V) (p₂ : Program (Fundef B) V) =>
        match_program
          (fun cu f tf =>
            transf_partial_fundef
              (tr_fun (ctx₁_for cu) (ctx₂_for cu)) f = .ok tf)
          Eq p₁ p₂) where
  transf_link := by
    intro p₁ p₂ tp₁ tp₂ p hl hm₁ hm₂
    obtain ⟨hlo₁, hlo₂⟩ := link_linkorder hl
    apply link_match_program
      (match_fundef := fun cu f tf =>
        transf_partial_fundef
          (tr_fun (ctx₁_for cu) (ctx₂_for cu)) f = .ok tf)
      (match_varinfo := Eq)
      (link_match_fundef := by
        intro ctx₁ ctx₂ f₁ tf₁ f₂ tf₂ f hlf htf₁ htf₂
        exact link_transf_partial_fundef
          (tr_fun (ctx₁_for ctx₁) (ctx₂_for ctx₁))
          (tr_fun (ctx₁_for ctx₂) (ctx₂_for ctx₂))
          hlf htf₁ htf₂)
      (link_match_varinfo := by
        intro v₁ tv₁ v₂ tv₂ v hlv hv₁ hv₂
        subst tv₁
        subst tv₂
        exact ⟨v, hlv, rfl⟩)
      hl hm₁ hm₂ hlo₁ hlo₂

/-- `Linking.TransfPartialLink`. -/
instance TransfPartialLink
    {A B V : Type u} [Linker V] (tr_fun : A → Res B) :
    TransfLink
      (fun (p₁ : Program (Fundef A) V) (p₂ : Program (Fundef B) V) =>
        match_program
          (fun _ f tf => transf_partial_fundef tr_fun f = .ok tf)
          Eq p₁ p₂) :=
  TransfPartialContextualLink
    (A := A) (B := B) (C := ULift.{u} Unit) (V := V)
    (tr_fun := fun _ => tr_fun) (ctx_for := fun _ => ULift.up ())

private theorem transf_partial_fundef_total {A B : Type u}
    (tr : A → B) (f : Fundef A) :
    transf_partial_fundef (fun a => .ok (tr a)) f =
      .ok (transf_fundef tr f) := by
  cases f <;> rfl

private theorem link_transf_fundef {A B : Type u}
    (tr₁ tr₂ : A → B) {f₁ f₂ f : Fundef A}
    (hl : link f₁ f₂ = some f) :
    ∃ tf,
      link (transf_fundef tr₁ f₁) (transf_fundef tr₂ f₂) = some tf ∧
      (tf = transf_fundef tr₁ f ∨ tf = transf_fundef tr₂ f) := by
  obtain ⟨tf, htf, hmatch | hmatch⟩ :=
    link_transf_partial_fundef (fun a => .ok (tr₁ a)) (fun a => .ok (tr₂ a))
      hl (transf_partial_fundef_total tr₁ f₁)
        (transf_partial_fundef_total tr₂ f₂)
  · refine ⟨tf, htf, Or.inl ?_⟩
    rw [transf_partial_fundef_total tr₁ f] at hmatch
    exact (Res.ok.inj hmatch).symm
  · refine ⟨tf, htf, Or.inr ?_⟩
    rw [transf_partial_fundef_total tr₂ f] at hmatch
    exact (Res.ok.inj hmatch).symm

/-- `Linking.TransfTotallContextualLink` (the double `l` follows CompCert). -/
instance TransfTotallContextualLink
    {A B C V : Type u} [Linker V]
    (tr_fun : C → A → B)
    (ctx_for : Program (Fundef A) V → C) :
    TransfLink
      (fun (p₁ : Program (Fundef A) V) (p₂ : Program (Fundef B) V) =>
        match_program
          (fun cu f tf => tf = transf_fundef (tr_fun (ctx_for cu)) f)
          Eq p₁ p₂) where
  transf_link := by
    intro p₁ p₂ tp₁ tp₂ p hl hm₁ hm₂
    obtain ⟨hlo₁, hlo₂⟩ := link_linkorder hl
    apply link_match_program
      (match_fundef := fun cu f tf =>
        tf = transf_fundef (tr_fun (ctx_for cu)) f)
      (match_varinfo := Eq)
      (link_match_fundef := by
        intro ctx₁ ctx₂ f₁ tf₁ f₂ tf₂ f hlf htf₁ htf₂
        subst tf₁
        subst tf₂
        exact link_transf_fundef
          (tr_fun (ctx_for ctx₁)) (tr_fun (ctx_for ctx₂)) hlf)
      (link_match_varinfo := by
        intro v₁ tv₁ v₂ tv₂ v hlv hv₁ hv₂
        subst tv₁
        subst tv₂
        exact ⟨v, hlv, rfl⟩)
      hl hm₁ hm₂ hlo₁ hlo₂

/-- `Linking.TransfTotalLink`. -/
instance TransfTotalLink
    {A B V : Type u} [Linker V] (tr_fun : A → B) :
    TransfLink
      (fun (p₁ : Program (Fundef A) V) (p₂ : Program (Fundef B) V) =>
        match_program
          (fun _ f tf => tf = transf_fundef tr_fun f)
          Eq p₁ p₂) :=
  TransfTotallContextualLink
    (A := A) (B := B) (C := ULift.{u} Unit) (V := V)
    (tr_fun := fun _ => tr_fun) (ctx_for := fun _ => ULift.up ())

/-! ## Linking a nonempty list of compilation units -/

/-- `Coqlib.nlist`, included here as the exact dependency of CompCert's
    list-linking layer. -/
inductive NList (A : Type u) : Type u where
  | nbase : A → NList A
  | ncons : A → NList A → NList A

/-- `Coqlib.nfirst`. -/
def NList.first {A : Type u} : NList A → A
  | .nbase a => a
  | .ncons a _ => a

/-- `Coqlib.nlast`. -/
def NList.last {A : Type u} : NList A → A
  | .nbase a => a
  | .ncons _ l => l.last

/-- `Coqlib.nIn`. -/
def NIn {A : Type u} (x : A) : NList A → Prop
  | .nbase a => a = x
  | .ncons a l => a = x ∨ NIn x l

/-- `Coqlib.nlist_forall2`. -/
inductive NListForall2 {A B : Type u} (R : A → B → Prop) :
    NList A → NList B → Prop where
  | nbase_forall2 {a b} : R a b →
      NListForall2 R (.nbase a) (.nbase b)
  | ncons_forall2 {a l b m} : R a b → NListForall2 R l m →
      NListForall2 R (.ncons a l) (.ncons b m)

/-- `Coqlib.nlist_forall2_imply`. -/
theorem NListForall2.imply {A B : Type u} {P₁ P₂ : A → B → Prop}
    {l₁ : NList A} {l₂ : NList B} (h : NListForall2 P₁ l₁ l₂)
    (himp : ∀ v₁ v₂, NIn v₁ l₁ → NIn v₂ l₂ →
      P₁ v₁ v₂ → P₂ v₁ v₂) :
    NListForall2 P₂ l₁ l₂ := by
  induction h with
  | nbase_forall2 hp =>
      exact .nbase_forall2 (himp _ _ rfl rfl hp)
  | @ncons_forall2 a l b m hp _ ih =>
      apply NListForall2.ncons_forall2
      · exact himp a b (Or.inl rfl) (Or.inl rfl) hp
      · apply ih
        intro v₁ v₂ hv₁ hv₂
        exact himp v₁ v₂ (Or.inr hv₁) (Or.inr hv₂)

/-- `Linking.link_list`. -/
def link_list {A : Type u} [Linker A] : NList A → Option A
  | .nbase a => some a
  | .ncons a l => (link_list l).bind (link a)

/-- `Linking.link_list_linkorder`. -/
theorem link_list_linkorder {A : Type u} [Linker A]
    {a : A} {l : NList A} {b : A}
    (hl : link_list l = some b) (hin : NIn a l) : linkorder a b := by
  induction l generalizing b with
  | nbase x =>
      simp only [link_list] at hl
      cases hl
      simp only [NIn] at hin
      cases hin
      exact linkorder_refl _
  | ncons x l ih =>
      simp only [link_list] at hl
      cases htail : link_list l with
      | none => simp [htail] at hl
      | some tail =>
        simp only [htail, Option.bind_some] at hl
        obtain ⟨hhead, htailorder⟩ := link_linkorder hl
        simp only [NIn] at hin
        rcases hin with heq | hin
        · subst x
          exact hhead
        · exact linkorder_trans (ih htail hin) htailorder

/-- `Linking.link_list_match`. -/
theorem link_list_match {A B : Type u} [Linker A] [Linker B]
    (prog_match : A → B → Prop) [TransfLink prog_match]
    {al : NList A} {bl : NList B}
    (hm : NListForall2 prog_match al bl) {a : A}
    (hl : link_list al = some a) :
    ∃ b, link_list bl = some b ∧ prog_match a b := by
  induction hm generalizing a with
  | nbase_forall2 hab =>
      simp only [link_list] at hl
      cases hl
      exact ⟨_, rfl, hab⟩
  | @ncons_forall2 ah al bh bl hab _ ih =>
      simp only [link_list] at hl
      cases hal : link_list al with
      | none => simp [hal] at hl
      | some atail =>
        simp only [hal, Option.bind_some] at hl
        obtain ⟨btail, hbl, hmatchtail⟩ := ih hal
        obtain ⟨b, hb, hmatch⟩ := transf_link hl hab hmatchtail
        refine ⟨b, ?_, hmatch⟩
        simp [link_list, hbl, hb]

/-! ## Linking and composition of compilation passes -/

/-- `Linking.Language`: a program type packaged with its linker. -/
structure Language : Type (u + 1) where
  lang_prog : Type u
  lang_link : Linker lang_prog

/-- `Linking.Language_gen`. -/
def Language_gen (A : Type u) (L : Linker A) : Language :=
  ⟨A, L⟩

/-- A packaged language supplies its linker as a typeclass instance. -/
instance Language.instLinker (l : Language) : Linker l.lang_prog :=
  l.lang_link

/-- `Linking.Pass`: a relational compilation pass together with its proof
    of compatibility with binary linking. -/
structure Pass (S T : Language.{u}) : Type (u + 1) where
  pass_match : S.lang_prog → T.lang_prog → Prop
  pass_match_link : @TransfLink S.lang_prog T.lang_prog
    S.lang_link T.lang_link pass_match

/-- `Linking.pass_identity`. -/
def pass_identity (l : Language) : Pass l l where
  pass_match := Eq
  pass_match_link :=
    { transf_link := by
        intro p₁ p₂ tp₁ tp₂ p hl hm₁ hm₂
        subst tp₁
        subst tp₂
        exact ⟨p, hl, rfl⟩ }

/-- `Linking.pass_compose`. -/
def pass_compose {l₁ l₂ l₃ : Language}
    (pass : Pass l₁ l₂) (pass' : Pass l₂ l₃) : Pass l₁ l₃ where
  pass_match := fun p₁ p₃ =>
    ∃ p₂, pass.pass_match p₁ p₂ ∧ pass'.pass_match p₂ p₃
  pass_match_link :=
    { transf_link := by
        intro p₁ p₂ tp₁ tp₂ p hl hm₁ hm₂
        obtain ⟨ip₁, hp₁, htp₁⟩ := hm₁
        obtain ⟨ip₂, hp₂, htp₂⟩ := hm₂
        obtain ⟨ip, hip, hpm⟩ :=
          @TransfLink.transf_link l₁.lang_prog l₂.lang_prog
            l₁.lang_link l₂.lang_link pass.pass_match
            pass.pass_match_link p₁ p₂ ip₁ ip₂ p hl hp₁ hp₂
        obtain ⟨tp, htp, htpm⟩ :=
          @TransfLink.transf_link l₂.lang_prog l₃.lang_prog
            l₂.lang_link l₃.lang_link pass'.pass_match
            pass'.pass_match_link ip₁ ip₂ tp₁ tp₂ ip hip htp₁ htp₂
        exact ⟨tp, htp, ip, hpm, htpm⟩ }

/-- `Linking.Passes`: a composable nonempty-or-empty chain of passes. -/
inductive Passes : Language.{u} → Language.{u} → Type (u + 1) where
  | pass_nil (l : Language.{u}) : Passes l l
  | pass_cons {l₁ l₂ l₃ : Language.{u}} :
      Pass l₁ l₂ → Passes l₂ l₃ → Passes l₁ l₃

/-- `Linking.compose_passes`. -/
def compose_passes : {l l' : Language.{u}} → Passes l l' → Pass l l'
  | _, _, .pass_nil l => pass_identity l
  | _, _, .pass_cons pass passes =>
      pass_compose pass (compose_passes passes)

/-- `Linking.nlist_forall2_identity`. -/
theorem NListForall2.identity {A : Type u} {la lb : NList A}
    (h : NListForall2 Eq la lb) : la = lb := by
  induction h with
  | nbase_forall2 hab =>
      cases hab
      rfl
  | ncons_forall2 hab _ ih =>
      cases hab
      cases ih
      rfl

/-- `Linking.nlist_forall2_compose_inv`. -/
theorem NListForall2.compose_inv {A B C : Type u}
    (R₁ : A → B → Prop) (R₂ : B → C → Prop)
    {la : NList A} {lc : NList C}
    (h : NListForall2 (fun a c => ∃ b, R₁ a b ∧ R₂ b c) la lc) :
    ∃ lb : NList B, NListForall2 R₁ la lb ∧ NListForall2 R₂ lb lc := by
  induction h with
  | nbase_forall2 hac =>
      obtain ⟨b, hab, hbc⟩ := hac
      exact ⟨.nbase b, .nbase_forall2 hab, .nbase_forall2 hbc⟩
  | ncons_forall2 hac _ ih =>
      obtain ⟨b, hab, hbc⟩ := hac
      obtain ⟨lb, hal, hlc⟩ := ih
      exact ⟨.ncons b lb, .ncons_forall2 hab hal,
        .ncons_forall2 hbc hlc⟩

/-- `Linking.link_list_compose_passes`: linking a list of units commutes
    with a composed chain of compilation passes. -/
theorem link_list_compose_passes {src tgt : Language.{u}}
    (passes : Passes src tgt)
    {src_units : NList src.lang_prog} {tgt_units : NList tgt.lang_prog}
    (hm : NListForall2 (compose_passes passes).pass_match src_units tgt_units)
    {src_prog : src.lang_prog}
    (hl : @link_list src.lang_prog src.lang_link src_units = some src_prog) :
    ∃ tgt_prog,
      @link_list tgt.lang_prog tgt.lang_link tgt_units = some tgt_prog ∧
      (compose_passes passes).pass_match src_prog tgt_prog := by
  induction passes with
  | pass_nil l =>
      change NListForall2 Eq src_units tgt_units at hm
      have hunits := NListForall2.identity hm
      subst tgt_units
      exact ⟨src_prog, hl, rfl⟩
  | @pass_cons l₁ l₂ l₃ pass passes ih =>
      change NListForall2
        (fun p₁ p₃ => ∃ p₂,
          pass.pass_match p₁ p₂ ∧
            (compose_passes passes).pass_match p₂ p₃)
        src_units tgt_units at hm
      obtain ⟨interm_units, hfirst, hrest⟩ :=
        NListForall2.compose_inv pass.pass_match
          (compose_passes passes).pass_match hm
      letI : TransfLink pass.pass_match := pass.pass_match_link
      obtain ⟨interm_prog, hinterm_link, hinterm_match⟩ :=
        link_list_match pass.pass_match hfirst hl
      obtain ⟨tgt_prog, htgt_link, htgt_match⟩ :=
        ih hrest hinterm_link
      exact ⟨tgt_prog, htgt_link, interm_prog, hinterm_match, htgt_match⟩

end LCC
