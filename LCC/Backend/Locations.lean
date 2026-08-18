/-
  LCC — Lean C Compiler
  Port of CompCert `backend/Locations.v`.

  Locations refine RTL pseudo-registers into allocatable machine registers
  and abstract stack slots.  The custom `Loc.diff` relation distinguishes
  genuinely disjoint locations from distinct but overlapping stack slots.
-/
import LCC.X86.Machregs
import LCC.Lib.Ordered

namespace LCC

/-! ## Stack slots and locations -/

/-- `Locations.slot`: the three classes of abstract stack slots. -/
inductive Slot : Type where
  | Local | Incoming | Outgoing
  deriving DecidableEq, Repr, Inhabited

abbrev slot := Slot

/-- `Locations.slot_eq`. -/
def slot_eq (p q : slot) : Decidable (p = q) := inferInstance

/-- `Locations.typesize`, measured in 32-bit words.  The name is qualified
    here to avoid collision with byte-sized `AST.typesize`. -/
def slot_typesize : Typ → Int
  | .Tint => 1
  | .Tlong => 2
  | .Tfloat => 2
  | .Tsingle => 1
  | .Tany32 => 1
  | .Tany64 => 2

theorem slot_typesize_pos (ty : Typ) : 0 < slot_typesize ty := by
  cases ty <;> decide

/-- `Locations.typealign`, measured in 32-bit words.  On the current x86-64
    target both 64-bit integer and floating-point alignment is two words. -/
def typealign : Typ → Int
  | .Tint => 1
  | .Tlong => 2
  | .Tfloat => 2
  | .Tsingle => 1
  | .Tany32 => 1
  | .Tany64 => 2

theorem typealign_pos (ty : Typ) : 0 < typealign ty := by
  cases ty <;> decide

/-- `Locations.typealign_typesize`. -/
theorem typealign_typesize (ty : Typ) : typealign ty ∣ slot_typesize ty := by
  cases ty <;> simp [typealign, slot_typesize]

/-- `Locations.loc`: a machine register or an abstract stack slot. -/
inductive Loc : Type where
  | R (r : mreg)
  | S (sl : slot) (pos : Int) (ty : Typ)
  deriving DecidableEq, Repr, Inhabited

abbrev loc := Loc

namespace Loc

/-- `Locations.Loc.type`. -/
def type : loc → Typ
  | .R r => mreg_type r
  | .S _ _ ty => ty

/-- `Locations.Loc.eq`. -/
def eq (p q : loc) : Decidable (p = q) := inferInstance

/-- `Locations.Loc.diff`: locations are disjoint (not merely unequal). -/
def diff : loc → loc → Prop
  | .R r₁, .R r₂ => r₁ ≠ r₂
  | .S s₁ d₁ t₁, .S s₂ d₂ t₂ =>
      s₁ ≠ s₂ ∨ d₁ + slot_typesize t₁ ≤ d₂ ∨
        d₂ + slot_typesize t₂ ≤ d₁
  | _, _ => True

/-- `Locations.Loc.diff_dec`. -/
def diff_dec : (l₁ l₂ : loc) → Decidable (diff l₁ l₂)
  | .R r₁, .R r₂ => inferInstanceAs (Decidable (r₁ ≠ r₂))
  | .R _, .S _ _ _ => isTrue trivial
  | .S _ _ _, .R _ => isTrue trivial
  | .S s₁ d₁ t₁, .S s₂ d₂ t₂ =>
      inferInstanceAs (Decidable
        (s₁ ≠ s₂ ∨ d₁ + slot_typesize t₁ ≤ d₂ ∨
          d₂ + slot_typesize t₂ ≤ d₁))

instance diffDecidable (l₁ l₂ : loc) : Decidable (diff l₁ l₂) :=
  diff_dec l₁ l₂

/-- `Locations.Loc.same_not_diff`. -/
theorem same_not_diff (l : loc) : ¬ diff l l := by
  cases l with
  | R r => simp [diff]
  | S sl pos ty =>
      intro h
      rcases h with hne | hle | hle
      · exact hne rfl
      · have hp := slot_typesize_pos ty
        omega
      · have hp := slot_typesize_pos ty
        omega

/-- `Locations.Loc.diff_not_eq`. -/
theorem diff_not_eq {l₁ l₂ : loc} (h : diff l₁ l₂) : l₁ ≠ l₂ := by
  intro e
  subst l₂
  exact same_not_diff l₁ h

/-- `Locations.Loc.diff_sym`. -/
theorem diff_sym {l₁ l₂ : loc} (h : diff l₁ l₂) : diff l₂ l₁ := by
  cases l₁ with
  | R r₁ =>
      cases l₂ with
      | R r₂ => exact fun e => h e.symm
      | S _ _ _ => trivial
  | S s₁ d₁ t₁ =>
      cases l₂ with
      | R _ => trivial
      | S s₂ d₂ t₂ =>
          rcases h with hne | hle | hle
          · exact Or.inl fun e => hne e.symm
          · exact Or.inr (Or.inr hle)
          · exact Or.inr (Or.inl hle)

/-- `Locations.Loc.notin`. -/
def notin (l : loc) : List loc → Prop
  | [] => True
  | l₁ :: ls => diff l l₁ ∧ notin l ls

/-- `Locations.Loc.notin_dec`. -/
def notin_dec (l : loc) : (ll : List loc) → Decidable (notin l ll)
  | [] => isTrue trivial
  | a :: ll =>
      match diff_dec l a, notin_dec l ll with
      | isTrue ha, isTrue ht => isTrue ⟨ha, ht⟩
      | isFalse ha, _ => isFalse fun h => ha h.1
      | _, isFalse ht => isFalse fun h => ht h.2

instance notinDecidable (l : loc) (ll : List loc) : Decidable (notin l ll) :=
  notin_dec l ll

/-- `Locations.Loc.notin_iff`. -/
theorem notin_iff (l : loc) (ll : List loc) :
    notin l ll ↔ ∀ l' ∈ ll, diff l l' := by
  induction ll with
  | nil => simp [notin]
  | cons a ll ih =>
      simp only [notin, ih, List.mem_cons]
      constructor
      · rintro ⟨ha, ht⟩ l' (rfl | hmem)
        · exact ha
        · exact ht l' hmem
      · intro h
        exact ⟨h a (Or.inl rfl), fun l' hmem => h l' (Or.inr hmem)⟩

/-- `Locations.Loc.notin_not_in`. -/
theorem notin_not_in {l : loc} {ll : List loc} (h : notin l ll) : l ∉ ll := by
  intro hmem
  exact same_not_diff l ((notin_iff l ll).mp h l hmem)

/-- `Locations.Loc.disjoint`. -/
def disjoint (l₁ l₂ : List loc) : Prop :=
  ∀ x₁ ∈ l₁, ∀ x₂ ∈ l₂, diff x₁ x₂

/-- `Locations.Loc.disjoint_cons_left`. -/
theorem disjoint_cons_left {a : loc} {l₁ l₂ : List loc}
    (h : disjoint (a :: l₁) l₂) : disjoint l₁ l₂ := by
  intro x₁ hx₁ x₂ hx₂
  exact h x₁ (List.mem_cons_of_mem a hx₁) x₂ hx₂

/-- `Locations.Loc.disjoint_cons_right`. -/
theorem disjoint_cons_right {a : loc} {l₁ l₂ : List loc}
    (h : disjoint l₁ (a :: l₂)) : disjoint l₁ l₂ := by
  intro x₁ hx₁ x₂ hx₂
  exact h x₁ hx₁ x₂ (List.mem_cons_of_mem a hx₂)

/-- `Locations.Loc.disjoint_sym`. -/
theorem disjoint_sym {l₁ l₂ : List loc} (h : disjoint l₁ l₂) :
    disjoint l₂ l₁ := by
  intro x₂ hx₂ x₁ hx₁
  exact diff_sym (h x₁ hx₁ x₂ hx₂)

/-- `Locations.Loc.in_notin_diff`. -/
theorem in_notin_diff {l₁ l₂ : loc} {ll : List loc}
    (hn : notin l₁ ll) (hm : l₂ ∈ ll) : diff l₁ l₂ :=
  (notin_iff l₁ ll).mp hn l₂ hm

/-- `Locations.Loc.notin_disjoint`. -/
theorem notin_disjoint {l₁ l₂ : List loc}
    (h : ∀ x ∈ l₁, notin x l₂) : disjoint l₁ l₂ := by
  intro x₁ hx₁ x₂ hx₂
  exact (notin_iff x₁ l₂).mp (h x₁ hx₁) x₂ hx₂

/-- `Locations.Loc.disjoint_notin`. -/
theorem disjoint_notin {l₁ l₂ : List loc} {x : loc}
    (h : disjoint l₁ l₂) (hx : x ∈ l₁) : notin x l₂ :=
  (notin_iff x l₂).mpr fun y hy => h x hx y hy

/-- `Locations.Loc.norepet`: pairwise disjointness within a location list. -/
inductive norepet : List loc → Prop where
  | norepet_nil : norepet []
  | norepet_cons (hd : loc) (tl : List loc) :
      notin hd tl → norepet tl → norepet (hd :: tl)

/-- `Locations.Loc.norepet_dec`. -/
def norepet_dec : (ll : List loc) → Decidable (norepet ll)
  | [] => isTrue .norepet_nil
  | a :: ll =>
      match notin_dec a ll, norepet_dec ll with
      | isTrue hn, isTrue ht => isTrue (.norepet_cons a ll hn ht)
      | isFalse hn, _ => isFalse fun h => by cases h; contradiction
      | _, isFalse ht => isFalse fun h => by cases h; contradiction

instance norepetDecidable (ll : List loc) : Decidable (norepet ll) :=
  norepet_dec ll

/-- `Locations.Loc.no_overlap`. -/
def no_overlap (l₁ l₂ : List loc) : Prop :=
  ∀ r ∈ l₁, ∀ s ∈ l₂, r = s ∨ diff r s

end Loc

/-! ## Location maps -/

namespace Locmap

/-- `Locations.Locmap.t`. -/
abbrev t := loc → Val

/-- `Locations.Locmap.init`. -/
def init (x : Val) : t := fun _ => x

/-- `Locations.Locmap.get`. -/
def get (l : loc) (m : t) : Val := m l

/-- `Locations.Locmap.set`, including overlap invalidation and stack-slot
    normalization. -/
def set (l : loc) (v : Val) (m : t) : t := fun p =>
  if l = p then
    match l with
    | .R _ => v
    | .S _ _ ty => Val.load_result (chunk_of_type ty) v
  else if Loc.diff l p then m p else Vundef

/-- `Locations.Locmap.gss`. -/
@[simp] theorem gss (l : loc) (v : Val) (m : t) :
    set l v m l =
      match l with
      | .R _ => v
      | .S _ _ ty => Val.load_result (chunk_of_type ty) v := by
  simp [set]

/-- `Locations.Locmap.gss_reg`. -/
@[simp] theorem gss_reg (r : mreg) (v : Val) (m : t) :
    set (.R r) v m (.R r) = v := by simp [set]

/-- `Locations.Locmap.gss_typed`. -/
theorem gss_typed (l : loc) (v : Val) (m : t)
    (h : Val.has_type v (Loc.type l)) : set l v m l = v := by
  rw [gss]
  cases l with
  | R _ => rfl
  | S _ _ ty => exact Val.load_result_same v ty h

/-- `Locations.Locmap.gso`. -/
theorem gso {l p : loc} (v : Val) (m : t) (h : Loc.diff l p) :
    set l v m p = m p := by
  simp [set, Loc.diff_not_eq h, h]

/-- `Locations.Locmap.undef`. -/
def undef : List loc → t → t
  | [], m => m
  | l :: ll, m => undef ll (set l Vundef m)

/-- `Locations.Locmap.guo`. -/
theorem guo (ll : List loc) (l : loc) (m : t) (h : Loc.notin l ll) :
    undef ll m l = m l := by
  induction ll generalizing m with
  | nil => rfl
  | cons a ll ih =>
      exact (ih (set a Vundef m) h.2).trans
        (gso Vundef m (Loc.diff_sym h.1))

private theorem set_preserves_undef (a l : loc) (m : t)
    (h : m l = Vundef) : set a Vundef m l = Vundef := by
  unfold set
  by_cases e : a = l
  · subst a
    simp only [ite_true]
    cases l with
    | R _ => rfl
    | S _ _ ty => cases ty <;> rfl
  · rw [if_neg e]
    by_cases d : Loc.diff a l
    · simp [d, h]
    · simp [d]

private theorem undef_preserves (ll : List loc) (l : loc) (m : t)
    (h : m l = Vundef) : undef ll m l = Vundef := by
  induction ll generalizing m with
  | nil => exact h
  | cons a ll ih => exact ih (set a Vundef m) (set_preserves_undef a l m h)

/-- `Locations.Locmap.gus`. -/
theorem gus (ll : List loc) (l : loc) (m : t) (h : l ∈ ll) :
    undef ll m l = Vundef := by
  induction ll generalizing m with
  | nil => cases h
  | cons a ll ih =>
      rcases List.mem_cons.mp h with rfl | hmem
      · change undef ll (set l Vundef m) l = Vundef
        apply undef_preserves
        rw [gss]
        cases l with
        | R _ => rfl
        | S _ _ ty => cases ty <;> rfl
      · exact ih (set a Vundef m) hmem

/-- `Locations.Locmap.getpair`. -/
def getpair (p : Rpair loc) (m : t) : Val :=
  match p with
  | .One l => m l
  | .Twolong l₁ l₂ => Val.longofwords (m l₁) (m l₂)

/-- `Locations.Locmap.setpair`. -/
def setpair (p : Rpair mreg) (v : Val) (m : t) : t :=
  match p with
  | .One r => set (.R r) v m
  | .Twolong hi lo => set (.R lo) (Val.loword v) (set (.R hi) (Val.hiword v) m)

/-- `Locations.Locmap.getpair_exten`. -/
theorem getpair_exten (p : Rpair loc) (ls₁ ls₂ : t)
    (h : ∀ l ∈ regs_of_rpair p, ls₂ l = ls₁ l) :
    getpair p ls₂ = getpair p ls₁ := by
  cases p with
  | One l => exact h l (by simp [regs_of_rpair])
  | Twolong hi lo =>
      simp only [getpair]
      rw [h hi (by simp [regs_of_rpair]), h lo (by simp [regs_of_rpair])]

/-- `Locations.Locmap.gpo`. -/
theorem gpo (p : Rpair mreg) (v : Val) (m : t) (l : loc)
    (h : forall_rpair (fun r => Loc.diff l (.R r)) p) :
    setpair p v m l = m l := by
  cases p with
  | One r => exact gso v m (Loc.diff_sym h)
  | Twolong hi lo =>
      rcases h with ⟨hhi, hlo⟩
      rw [setpair, gso (Val.loword v) _ (Loc.diff_sym hlo),
        gso (Val.hiword v) m (Loc.diff_sym hhi)]

/-- `Locations.Locmap.setres`. -/
def setres : BuiltinRes mreg → Val → t → t
  | .BR r, v, m => set (.R r) v m
  | .BR_none, _, m => m
  | .BR_splitlong hi lo, v, m =>
      setres lo (Val.loword v) (setres hi (Val.hiword v) m)

end Locmap

/-! ## Total ordering over locations -/

namespace IndexedTyp

def index : Typ → Pos
  | .Tany32 => Pos.ofNat 1
  | .Tint => Pos.ofNat 2
  | .Tsingle => Pos.ofNat 3
  | .Tany64 => Pos.ofNat 4
  | .Tfloat => Pos.ofNat 5
  | .Tlong => Pos.ofNat 6

theorem index_injective : Function.Injective index := by
  intro x y
  cases x <;> cases y <;> decide

def type : IndexedType where
  Key := Typ
  index := index
  index_injective := index_injective
  keyDecidableEq := inferInstance

end IndexedTyp

instance typOrderedIndexed : OrderedIndexedType Typ where
  index := IndexedTyp.index
  index_inj := IndexedTyp.index_injective

namespace OrderedTyp

@[reducible] def order : OrderedType Typ := OrderedIndexed Typ
def lt (x y : Typ) : Prop := Pos.lt (IndexedTyp.index x) (IndexedTyp.index y)
def compare (x y : Typ) : Ordering :=
  OrderedType.compare (IndexedTyp.index x) (IndexedTyp.index y)
theorem lt_trans {x y z : Typ} : lt x y → lt y z → lt x z := Pos.lt_trans
theorem lt_not_eq {x y : Typ} (h : lt x y) : x ≠ y := fun e => by
  subst y
  exact Pos.lt_irrefl _ h
theorem compare_lt {x y : Typ} (h : compare x y = .lt) : lt x y :=
  OrderedType.compare_lt h
theorem compare_eq {x y : Typ} (h : compare x y = .eq) : x = y :=
  IndexedTyp.index_injective (OrderedType.compare_eq h)
theorem compare_gt {x y : Typ} (h : compare x y = .gt) : lt y x :=
  OrderedType.compare_gt h

end OrderedTyp

namespace IndexedSlot

def index : slot → Pos
  | .Local => Pos.ofNat 1
  | .Incoming => Pos.ofNat 2
  | .Outgoing => Pos.ofNat 3

theorem index_injective : Function.Injective index := by
  intro x y
  cases x <;> cases y <;> decide

def type : IndexedType where
  Key := slot
  index := index
  index_injective := index_injective
  keyDecidableEq := inferInstance

end IndexedSlot

instance slotOrderedIndexed : OrderedIndexedType slot where
  index := IndexedSlot.index
  index_inj := IndexedSlot.index_injective

namespace OrderedSlot

@[reducible] def order : OrderedType slot := OrderedIndexed slot
def lt (x y : slot) : Prop := Pos.lt (IndexedSlot.index x) (IndexedSlot.index y)
def compare (x y : slot) : Ordering :=
  OrderedType.compare (IndexedSlot.index x) (IndexedSlot.index y)
theorem lt_trans {x y z : slot} : lt x y → lt y z → lt x z := Pos.lt_trans
theorem lt_not_eq {x y : slot} (h : lt x y) : x ≠ y := fun e => by
  subst y
  exact Pos.lt_irrefl _ h
theorem compare_lt {x y : slot} (h : compare x y = .lt) : lt x y :=
  OrderedType.compare_lt h
theorem compare_eq {x y : slot} (h : compare x y = .eq) : x = y :=
  IndexedSlot.index_injective (OrderedType.compare_eq h)
theorem compare_gt {x y : slot} (h : compare x y = .gt) : lt y x :=
  OrderedType.compare_gt h

end OrderedSlot

namespace OrderedLoc

/-- `Locations.OrderedLoc.lt`: registers precede slots; slots are ordered
    lexicographically by kind, offset, and type. -/
def lt : loc → loc → Prop
  | .R r₁, .R r₂ => Pos.lt (IndexedMreg.index r₁) (IndexedMreg.index r₂)
  | .R _, .S _ _ _ => True
  | .S _ _ _, .R _ => False
  | .S sl₁ ofs₁ ty₁, .S sl₂ ofs₂ ty₂ =>
      OrderedSlot.lt sl₁ sl₂ ∨
        (sl₁ = sl₂ ∧ (ofs₁ < ofs₂ ∨
          (ofs₁ = ofs₂ ∧ OrderedTyp.lt ty₁ ty₂)))

/-- `Locations.OrderedLoc.compare`. -/
def compare : loc → loc → Ordering
  | .R r₁, .R r₂ =>
      OrderedType.compare (IndexedMreg.index r₁) (IndexedMreg.index r₂)
  | .R _, .S _ _ _ => .lt
  | .S _ _ _, .R _ => .gt
  | .S sl₁ ofs₁ ty₁, .S sl₂ ofs₂ ty₂ =>
      match OrderedSlot.compare sl₁ sl₂ with
      | .lt => .lt
      | .gt => .gt
      | .eq =>
          match OrderedType.compare ofs₁ ofs₂ with
          | .lt => .lt
          | .gt => .gt
          | .eq => OrderedTyp.compare ty₁ ty₂

theorem lt_trans {x y z : loc} (hxy : lt x y) (hyz : lt y z) : lt x z := by
  cases x with
  | R rx =>
      cases y with
      | R ry =>
          cases z with
          | R rz => exact Pos.lt_trans hxy hyz
          | S _ _ _ => trivial
      | S sy oy ty =>
          cases z with
          | R _ => contradiction
          | S _ _ _ => trivial
  | S sx ox tx =>
      cases y with
      | R _ => contradiction
      | S sy oy ty =>
          cases z with
          | R _ => contradiction
          | S sz oz tz =>
              rcases hxy with hxy | ⟨esxy, hxy⟩
              · rcases hyz with hyz | ⟨eyz, _⟩
                · exact Or.inl (OrderedSlot.lt_trans hxy hyz)
                · exact Or.inl (eyz ▸ hxy)
              · rcases hyz with hyz | ⟨eyz, hyz⟩
                · exact Or.inl (esxy ▸ hyz)
                · subst sy
                  subst sz
                  right
                  refine ⟨rfl, ?_⟩
                  rcases hxy with hxy | ⟨eoxy, hxy⟩
                  · rcases hyz with hyz | ⟨eoyz, _⟩
                    · exact Or.inl (Int.lt_trans hxy hyz)
                    · exact Or.inl (eoyz ▸ hxy)
                  · rcases hyz with hyz | ⟨eoyz, hyz⟩
                    · exact Or.inl (eoxy ▸ hyz)
                    · subst oy
                      subst oz
                      exact Or.inr ⟨rfl, OrderedTyp.lt_trans hxy hyz⟩

theorem lt_not_eq {x y : loc} (h : lt x y) : x ≠ y := by
  intro e
  subst y
  cases x with
  | R r => exact Pos.lt_irrefl _ h
  | S sl ofs ty =>
      rcases h with h | ⟨_, h⟩
      · exact OrderedSlot.lt_not_eq h rfl
      · rcases h with h | ⟨_, h⟩
        · exact Int.lt_irrefl _ h
        · exact OrderedTyp.lt_not_eq h rfl

theorem compare_lt {x y : loc} (h : compare x y = .lt) : lt x y := by
  cases x with
  | R rx =>
      cases y with
      | R ry => exact OrderedType.compare_lt h
      | S _ _ _ => trivial
  | S sx ox tx =>
      cases y with
      | R _ => simp [compare] at h
      | S sy oy ty =>
          simp only [compare] at h
          cases hs : OrderedSlot.compare sx sy with
          | lt => exact Or.inl (OrderedSlot.compare_lt hs)
          | gt => simp [hs] at h
          | eq =>
              have es : sx = sy := OrderedSlot.compare_eq hs
              rw [hs] at h
              cases ho : OrderedType.compare ox oy with
              | lt => exact Or.inr ⟨es, Or.inl (OrderedType.compare_lt ho)⟩
              | gt => simp [ho] at h
              | eq =>
                  have eo : ox = oy := OrderedType.compare_eq ho
                  rw [ho] at h
                  exact Or.inr ⟨es, Or.inr ⟨eo, OrderedTyp.compare_lt h⟩⟩

theorem compare_eq {x y : loc} (h : compare x y = .eq) : x = y := by
  cases x with
  | R rx =>
      cases y with
      | R ry =>
          have ei : IndexedMreg.index rx = IndexedMreg.index ry :=
            OrderedType.compare_eq h
          exact congrArg Loc.R (IndexedMreg.index_injective ei)
      | S _ _ _ => simp [compare] at h
  | S sx ox tx =>
      cases y with
      | R _ => simp [compare] at h
      | S sy oy ty =>
          simp only [compare] at h
          cases hs : OrderedSlot.compare sx sy with
          | lt => simp [hs] at h
          | gt => simp [hs] at h
          | eq =>
              have es : sx = sy := OrderedSlot.compare_eq hs
              rw [hs] at h
              cases ho : OrderedType.compare ox oy with
              | lt => simp [ho] at h
              | gt => simp [ho] at h
              | eq =>
                  have eo : ox = oy := OrderedType.compare_eq ho
                  rw [ho] at h
                  have et : tx = ty := OrderedTyp.compare_eq h
                  subst sy
                  subst oy
                  subst ty
                  rfl

theorem compare_gt {x y : loc} (h : compare x y = .gt) : lt y x := by
  cases x with
  | R rx =>
      cases y with
      | R ry => exact OrderedType.compare_gt h
      | S _ _ _ => simp [compare] at h
  | S sx ox tx =>
      cases y with
      | R _ => trivial
      | S sy oy ty =>
          simp only [compare] at h
          cases hs : OrderedSlot.compare sx sy with
          | lt => simp [hs] at h
          | gt => exact Or.inl (OrderedSlot.compare_gt hs)
          | eq =>
              have es : sx = sy := OrderedSlot.compare_eq hs
              rw [hs] at h
              cases ho : OrderedType.compare ox oy with
              | lt => simp [ho] at h
              | gt => exact Or.inr ⟨es.symm, Or.inl (OrderedType.compare_gt ho)⟩
              | eq =>
                  have eo : ox = oy := OrderedType.compare_eq ho
                  rw [ho] at h
                  exact Or.inr ⟨es.symm,
                    Or.inr ⟨eo.symm, OrderedTyp.compare_gt h⟩⟩

/-- The `OrderedType` instance consumed by finite maps and sets. -/
instance orderedLoc : OrderedType loc where
  lt := lt
  lt_trans := lt_trans
  lt_not_eq := lt_not_eq
  compare := compare
  compare_lt := compare_lt
  compare_eq := compare_eq
  compare_gt := compare_gt

/-! ### Ordering bounds for the disjointness relation -/

/-- `Locations.OrderedLoc.diff_low_bound`. -/
def diff_low_bound : loc → loc
  | l@(.R _) => l
  | .S sl ofs _ => .S sl (ofs - 1) .Tany64

/-- `Locations.OrderedLoc.diff_high_bound`. -/
def diff_high_bound : loc → loc
  | l@(.R _) => l
  | .S sl ofs ty => .S sl (ofs + slot_typesize ty - 1) .Tlong

/-- `Locations.OrderedLoc.outside_interval_diff`. -/
theorem outside_interval_diff (l l' : loc)
    (h : lt l' (diff_low_bound l) ∨ lt (diff_high_bound l) l') :
    Loc.diff l l' := by
  cases l with
  | R r =>
      cases l' with
      | R r' =>
          intro e
          subst r'
          rcases h with h | h <;> exact Pos.lt_irrefl _ h
      | S _ _ _ => trivial
  | S sl ofs ty =>
      cases l' with
      | R _ => trivial
      | S sl' ofs' ty' =>
          cases sl <;> cases sl' <;> cases ty <;> cases ty' <;>
            simp_all [diff_low_bound, diff_high_bound, lt, Loc.diff,
              OrderedSlot.lt, IndexedSlot.index, OrderedTyp.lt,
              IndexedTyp.index, slot_typesize, Pos.lt, Pos.toNat,
              Pos.ofNat, Pos.toNat_succ] <;>
            omega

/-- `Locations.OrderedLoc.diff_outside_interval`. -/
theorem diff_outside_interval (l l' : loc) (h : Loc.diff l l') :
    lt l' (diff_low_bound l) ∨ lt (diff_high_bound l) l' := by
  cases l with
  | R r =>
      cases l' with
      | R r' =>
          have hi : IndexedMreg.index r ≠ IndexedMreg.index r' :=
            fun e => h (IndexedMreg.index_injective e)
          have hn : (IndexedMreg.index r).toNat ≠
              (IndexedMreg.index r').toNat :=
            fun e => hi (Pos.toNat_injective _ _ e)
          simp only [diff_low_bound, diff_high_bound, lt, Pos.lt]
          omega
      | S _ _ _ => exact Or.inr trivial
  | S sl ofs ty =>
      cases l' with
      | R _ => exact Or.inl trivial
      | S sl' ofs' ty' =>
          cases sl <;> cases sl' <;> cases ty <;> cases ty' <;>
            simp_all [diff_low_bound, diff_high_bound, lt, Loc.diff,
              OrderedSlot.lt, IndexedSlot.index, OrderedTyp.lt,
              IndexedTyp.index, slot_typesize, Pos.lt, Pos.toNat,
              Pos.ofNat, Pos.toNat_succ] <;>
            omega

end OrderedLoc

end LCC
