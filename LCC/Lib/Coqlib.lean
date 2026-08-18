/-
  LCC — Lean C Compiler
  Port of CompCert `lib/Coqlib.v` — general-purpose definitions and lemmas
  over lists, arithmetic, etc., used throughout the development.

  Much of Coqlib.v duplicates what Lean core / Std already provide
  (e.g. decidable equality helpers, `Nat`/`Int` lemmas, `omega` replaces the
  `xomega`/`lia` wrappers). We only port what has no core equivalent, keeping
  CompCert's names so later files translate mechanically.

  Coqlib.v content subsumed by Lean core (not ported):
  - Tactics: `inv` → `cases`/`rcases`, `lia`/`xomega` → `omega`,
    `decEq` → `congrArg`/`omega`, `exploit` → term application.
  - `peq`, `zeq`, `zlt`, `zle`, `option_eq`, `list_norepet_dec`-style
    sumbools → `Decidable` instances plus `if h : _ then _ else _`;
    `peq_true`/`zeq_true`/`dec_eq_true`/`pred_dec_true` etc. → `if_pos`,
    `if_neg`, `simp`.
  - `proj_sumbool` → `decide` / `Decidable` coercions.
  - `option_map` → `Option.map`; `sum_left_map` → trivial `match`.
  - `nth_error` lemmas → `List.getElem?` API; `list_drop` → `List.drop`;
    `incl` → `List.Subset` (`⊆`); `In` → `List.Mem` (`∈`);
    `is_tail` → `List.IsSuffix` (`<:+`); `list_map_*` → `List.map` API;
    `app_ass` etc. → `List.append_assoc` and friends.
-/
import LCC.Lib.Positive

namespace LCC

/-! ## Definitions and theorems over the type `positive`

`Plt`/`Ple` and their basic properties (Coqlib.v lines on `Plt`, `Ple`).
We define them on LCC's `Pos` via the `toNat` interpretation, which makes
`omega` applicable after unfolding.  The Peano-style `positive_rec` and its
induction law are implemented through the same interpretation. -/

namespace Pos

/-- `Coqlib.Plt`: strict order on positives, via the `Nat` interpretation. -/
def lt (p q : Pos) : Prop := p.toNat < q.toNat

/-- `Coqlib.Ple`: non-strict order on positives. -/
def le (p q : Pos) : Prop := p.toNat ≤ q.toNat

/-- `Coqlib.plt`: decidability of `Plt`. -/
instance (p q : Pos) : Decidable (lt p q) :=
  inferInstanceAs (Decidable (p.toNat < q.toNat))

/-- Decidability of `Ple`. -/
instance (p q : Pos) : Decidable (le p q) :=
  inferInstanceAs (Decidable (p.toNat ≤ q.toNat))

/-- `Coqlib.Plt_ne`. -/
theorem lt_ne {p q : Pos} (h : lt p q) : p ≠ q := by
  intro he; subst he; exact Nat.lt_irrefl _ h

/-- `Coqlib.Plt_strict`. -/
theorem lt_irrefl (p : Pos) : ¬ lt p p := Nat.lt_irrefl _

/-- `Coqlib.Plt_trans`. -/
theorem lt_trans {p q r : Pos} (h1 : lt p q) (h2 : lt q r) : lt p r :=
  Nat.lt_trans h1 h2

/-- `Coqlib.Plt_succ`. -/
theorem lt_succ (p : Pos) : lt p p.succ := by
  show p.toNat < p.succ.toNat
  rw [toNat_succ]; omega

/-- `Coqlib.Plt_trans_succ`. -/
theorem lt_trans_succ {p q : Pos} (h : lt p q) : lt p q.succ :=
  lt_trans h (lt_succ q)

/-- `Coqlib.Plt_succ_inv`. -/
theorem lt_succ_inv {p q : Pos} (h : lt p q.succ) : lt p q ∨ p = q := by
  have hs : p.toNat < q.toNat + 1 := by rw [← toNat_succ]; exact h
  cases Nat.lt_or_ge p.toNat q.toNat with
  | inl h' => exact Or.inl h'
  | inr h' => exact Or.inr (toNat_injective p q (by omega))

/-- `Coqlib.Ple_refl`. -/
theorem le_refl (p : Pos) : le p p := Nat.le_refl _

/-- `Coqlib.Ple_trans`. -/
theorem le_trans {p q r : Pos} (h1 : le p q) (h2 : le q r) : le p r :=
  Nat.le_trans h1 h2

/-- `Coqlib.Plt_Ple`. -/
theorem lt_le {p q : Pos} (h : lt p q) : le p q := Nat.le_of_lt h

/-- `Coqlib.Ple_succ`. -/
theorem le_succ (p : Pos) : le p p.succ := lt_le (lt_succ p)

/-- `Coqlib.Plt_Ple_trans`. -/
theorem lt_le_trans {p q r : Pos} (h1 : lt p q) (h2 : le q r) : lt p r :=
  Nat.lt_of_lt_of_le h1 h2

/-- `Coqlib.Ple` + `Plt` totality helper: `le` antisymmetry (used to convert
    between the two orders; Coq gets it from `Pos.le_antisym`). -/
theorem le_antisymm {p q : Pos} (h1 : le p q) (h2 : le q p) : p = q :=
  toNat_injective p q (Nat.le_antisymm h1 h2)

private theorem toNat_ofNat_succ (n : Nat) :
    (Pos.ofNat (n + 1)).toNat = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [Pos.ofNat, Pos.toNat_succ, ih]

private theorem ofNat_toNat (p : Pos) : Pos.ofNat p.toNat = p := by
  apply Pos.toNat_injective
  have hp : 1 ≤ p.toNat := by have := Pos.toNat_pos p; omega
  have h := toNat_ofNat_succ (p.toNat - 1)
  rwa [Nat.sub_add_cancel hp] at h

private def positiveRecNat (v₁ : A) (f : Pos → A → A) : Nat → A
  | 0 => v₁
  | 1 => v₁
  | n + 2 => f (Pos.ofNat (n + 1)) (positiveRecNat v₁ f (n + 1))

private theorem positiveRecNat_succ (v₁ : A) (f : Pos → A → A)
    (n : Nat) (hn : 0 < n) :
    positiveRecNat v₁ f (n + 1) =
      f (Pos.ofNat n) (positiveRecNat v₁ f n) := by
  cases n with
  | zero => omega
  | succ n => rfl

/-- `Coqlib.positive_rec`: recursion over positives in the order
    `1, 2, 3, ...`, rather than over their binary constructors. -/
def positiveRec (v₁ : A) (f : Pos → A → A) (p : Pos) : A :=
  positiveRecNat v₁ f p.toNat

/-- `Coqlib.positive_rec_base`. -/
@[simp] theorem positiveRec_base (v₁ : A) (f : Pos → A → A) :
    positiveRec v₁ f .xH = v₁ := rfl

/-- `Coqlib.positive_rec_succ`. -/
theorem positiveRec_succ (v₁ : A) (f : Pos → A → A) (p : Pos) :
    positiveRec v₁ f p.succ = f p (positiveRec v₁ f p) := by
  unfold positiveRec
  rw [Pos.toNat_succ, positiveRecNat_succ v₁ f p.toNat (Pos.toNat_pos p),
    ofNat_toNat]

/-- `Coqlib.positive_Peano_ind`. -/
theorem positivePeanoInd (P : Pos → Prop) (base : P .xH)
    (step : ∀ p, P p → P p.succ) : ∀ p, P p := by
  intro p
  let rel : Pos → Pos → Prop := fun x y => x.toNat < y.toNat
  have hwf : WellFounded rel := InvImage.wf Pos.toNat Nat.lt_wfRel.wf
  apply WellFounded.induction hwf p
  intro x ih
  by_cases hone : x = .xH
  · simpa [hone] using base
  · have hx : 1 < x.toNat := by
      have hpos := Pos.toNat_pos x
      by_cases hlt : 1 < x.toNat
      · exact hlt
      · have heq : x.toNat = 1 := by omega
        exact (hone (Pos.toNat_injective x .xH heq)).elim
    let pred := Pos.ofNat (x.toNat - 1)
    have hpredNat : pred.toNat = x.toNat - 1 := by
      dsimp [pred]
      have h := toNat_ofNat_succ (x.toNat - 2)
      have htwo : 2 ≤ x.toNat := by omega
      rwa [show x.toNat - 2 + 1 = x.toNat - 1 by omega] at h
    have hpred : rel pred x := by
      simp only [rel, hpredNat]
      omega
    have hsucc : pred.succ = x := by
      apply Pos.toNat_injective
      rw [Pos.toNat_succ, hpredNat]
      omega
    rw [← hsucc]
    exact step pred (ih pred hpred)

end Pos

/-! ## Definitions and theorems over the type `Z`

The `zeq/zlt/zle` sumbools and the `Zdiv`/`Zmod`/`Zmin`/`Zmax` lemma block are
subsumed by `Int` core lemmas plus `omega`. The `two_power_nat`/`two_p`
lemmas belong with the port of `lib/Integers.v` and are not ported here.

Note on division: Coq's `Z.div` is floor division; Lean's `/` on `Int` is
Euclidean division (`Int.ediv`). The two agree whenever the divisor is
positive, which every `align` lemma assumes. -/

/-- `Coqlib.align`: `align n amount` is the smallest multiple of `amount`
    greater than or equal to `n` (for `amount > 0`). -/
def align (n : Int) (amount : Int) : Int :=
  ((n + amount - 1) / amount) * amount

/-- `Coqlib.align_le`. -/
theorem align_le (x y : Int) (h : 0 < y) : x ≤ align x y := by
  unfold align
  have h1 := Int.emod_add_mul_ediv (x + y - 1) y
  have h2 := Int.emod_nonneg (x + y - 1) (by omega : y ≠ 0)
  have h3 := Int.emod_lt_of_pos (x + y - 1) h
  rw [Int.mul_comm]
  omega

/-- `Coqlib.align_divides`. -/
theorem align_divides (x y : Int) (_ : 0 < y) : y ∣ align x y :=
  ⟨(x + y - 1) / y, Int.mul_comm _ _⟩

/-- `Coqlib.align_lt`. -/
theorem align_lt (x y : Int) (h : 0 < y) : align x y < x + y := by
  unfold align
  have h1 := Int.emod_add_mul_ediv (x + y - 1) y
  have h2 := Int.emod_nonneg (x + y - 1) (by omega : y ≠ 0)
  have h3 := Int.emod_lt_of_pos (x + y - 1) h
  rw [Int.mul_comm]
  omega

/-- `Coqlib.align_same`: aligning a value already divisible is the identity. -/
theorem align_same (x y : Int) (h : 0 < y) (hdvd : y ∣ x) : align x y = x := by
  obtain ⟨k, rfl⟩ := hdvd
  unfold align
  have e1 : y * k + y - 1 = (y - 1) + k * y := by rw [Int.mul_comm]; omega
  rw [e1, Int.add_mul_ediv_right _ _ (by omega : y ≠ 0),
      Int.ediv_eq_zero_of_lt (by omega) (by omega), Int.zero_add, Int.mul_comm]

/-- `Coqlib.floor`: `floor n amount` is the greatest multiple of `amount`
    less than or equal to `n` (for `amount > 0`). -/
def floor (n : Int) (amount : Int) : Int := (n / amount) * amount

/-- `Coqlib.floor_interval`. -/
theorem floor_interval (x y : Int) (h : 0 < y) :
    floor x y ≤ x ∧ x < floor x y + y := by
  unfold floor
  have h1 := Int.emod_add_mul_ediv x y
  have h2 := Int.emod_nonneg x (by omega : y ≠ 0)
  have h3 := Int.emod_lt_of_pos x h
  rw [Int.mul_comm]
  omega

/-- `Coqlib.floor_divides`. -/
theorem floor_divides (x y : Int) (_ : 0 < y) : y ∣ floor x y :=
  ⟨x / y, Int.mul_comm _ _⟩

/-! ## Definitions and theorems on the data types `option`, `sum` and `prod`

`option_eq` is subsumed by the derived `DecidableEq (Option A)`;
`option_map` by `Option.map`; `sum_left_map` by a one-line `match`;
the `#1`/`#2` pair notations by `Prod.fst`/`Prod.snd`. -/

/-- `Coqlib.option_rel`: lifting a relation to option types. -/
inductive OptionRel (R : A → B → Prop) : Option A → Option B → Prop where
  | none : OptionRel R none none
  | some {x y} : R x y → OptionRel R (some x) (some y)

/-! ## Definitions and theorems on the data type `list` -/

/-! ### `list_forall2` -/

/-- `Coqlib.list_forall2`: elementwise relation between two lists of equal
    length. Lean core has `List.Forall₂` only in Mathlib, so we port it. -/
inductive ListForall2 (P : A → B → Prop) : List A → List B → Prop where
  | nil : ListForall2 P [] []
  | cons {a1 b1 al bl} :
      P a1 b1 → ListForall2 P al bl → ListForall2 P (a1 :: al) (b1 :: bl)

namespace ListForall2

/-- `Coqlib.list_forall2_length`. -/
theorem length_eq {P : A → B → Prop} :
    ∀ {al bl}, ListForall2 P al bl → al.length = bl.length := by
  intro al bl h
  induction h with
  | nil => rfl
  | cons _ _ ih => simpa using ih

/-- `Coqlib.list_forall2_imply`. -/
theorem imply {P Q : A → B → Prop} (hpq : ∀ a b, P a b → Q a b) :
    ∀ {al bl}, ListForall2 P al bl → ListForall2 Q al bl := by
  intro al bl h
  induction h with
  | nil => exact .nil
  | cons hp _ ih => exact .cons (hpq _ _ hp) ih

/-- `Coqlib.list_forall2_app`. -/
theorem app {P : A → B → Prop} {a1 b1 a2 b2 : List _}
    (h1 : ListForall2 P a1 b1) (h2 : ListForall2 P a2 b2) :
    ListForall2 P (a1 ++ a2) (b1 ++ b2) := by
  induction h1 with
  | nil => exact h2
  | cons hp _ ih => exact .cons hp ih

/-- `Coqlib.list_forall2_in_left`. -/
theorem in_left {P : A → B → Prop} {x1 : A} :
    ∀ {l1 l2}, ListForall2 P l1 l2 → x1 ∈ l1 → ∃ x2, x2 ∈ l2 ∧ P x1 x2 := by
  intro l1 l2 h
  induction h with
  | nil => intro hin; simp at hin
  | cons hp _ ih =>
    intro hin
    rcases List.mem_cons.mp hin with rfl | hin'
    · exact ⟨_, List.mem_cons_self .., hp⟩
    · obtain ⟨x2, hm, hpx⟩ := ih hin'
      exact ⟨x2, List.mem_cons_of_mem _ hm, hpx⟩

/-- `Coqlib.list_forall2_in_right`. -/
theorem in_right {P : A → B → Prop} {x2 : B} :
    ∀ {l1 l2}, ListForall2 P l1 l2 → x2 ∈ l2 → ∃ x1, x1 ∈ l1 ∧ P x1 x2 := by
  intro l1 l2 h
  induction h with
  | nil => intro hin; simp at hin
  | cons hp _ ih =>
    intro hin
    rcases List.mem_cons.mp hin with rfl | hin'
    · exact ⟨_, List.mem_cons_self .., hp⟩
    · obtain ⟨x1, hm, hpx⟩ := ih hin'
      exact ⟨x1, List.mem_cons_of_mem _ hm, hpx⟩

end ListForall2

/-! ### `list_disjoint` -/

/-- `Coqlib.list_disjoint`: the two lists have no element in common. -/
def ListDisjoint (l1 l2 : List A) : Prop :=
  ∀ x y, x ∈ l1 → y ∈ l2 → x ≠ y

namespace ListDisjoint

/-- `Coqlib.list_disjoint_cons_l`. -/
theorem cons_l {a : A} {l1 l2 : List A}
    (h : ListDisjoint l1 l2) (ha : a ∉ l2) : ListDisjoint (a :: l1) l2 := by
  intro x y hx hy he
  subst he
  rcases List.mem_cons.mp hx with rfl | hx'
  · exact ha hy
  · exact h x x hx' hy rfl

/-- `Coqlib.list_disjoint_cons_r`. -/
theorem cons_r {a : A} {l1 l2 : List A}
    (h : ListDisjoint l1 l2) (ha : a ∉ l1) : ListDisjoint l1 (a :: l2) := by
  intro x y hx hy he
  subst he
  rcases List.mem_cons.mp hy with rfl | hy'
  · exact ha hx
  · exact h x x hx hy' rfl

/-- `Coqlib.list_disjoint_cons_left`. -/
theorem cons_left {a : A} {l1 l2 : List A}
    (h : ListDisjoint (a :: l1) l2) : ListDisjoint l1 l2 :=
  fun x y hx hy => h x y (List.mem_cons_of_mem _ hx) hy

/-- `Coqlib.list_disjoint_cons_right`. -/
theorem cons_right {a : A} {l1 l2 : List A}
    (h : ListDisjoint l1 (a :: l2)) : ListDisjoint l1 l2 :=
  fun x y hx hy => h x y hx (List.mem_cons_of_mem _ hy)

/-- `Coqlib.list_disjoint_notin`. -/
theorem notin {l1 l2 : List A} {a : A}
    (h : ListDisjoint l1 l2) (ha : a ∈ l1) : a ∉ l2 :=
  fun hb => h a a ha hb rfl

/-- `Coqlib.list_disjoint_sym`. -/
theorem symm {l1 l2 : List A} (h : ListDisjoint l1 l2) : ListDisjoint l2 l1 :=
  fun x y hx hy he => h y x hy hx he.symm

/-- `Coqlib.list_disjoint_dec`. -/
instance dec [DecidableEq A] (l1 l2 : List A) : Decidable (ListDisjoint l1 l2) :=
  decidable_of_iff (∀ x ∈ l1, x ∉ l2) <| by
    constructor
    · intro h x y hx hy he; subst he; exact h x hx hy
    · intro h x hx hy; exact h x x hx hy rfl

end ListDisjoint

/-! ### `list_norepet` -/

/-- `Coqlib.list_norepet`: the list contains no repeated element.
    (Lean core's `List.Nodup` is the `Pairwise`-based equivalent; we keep
    CompCert's inductive shape so its proofs translate mechanically.) -/
inductive ListNorepet : List A → Prop where
  | nil : ListNorepet ([] : List A)
  | cons {hd : A} {tl : List A} :
      hd ∉ tl → ListNorepet tl → ListNorepet (hd :: tl)

namespace ListNorepet

/-- `Coqlib.list_norepet_dec`. -/
instance dec [DecidableEq A] : (l : List A) → Decidable (ListNorepet l)
  | [] => .isTrue .nil
  | a :: l =>
    match dec l with
    | .isTrue h =>
      if hm : a ∈ l then
        .isFalse fun hn => by cases hn with | cons hni _ => exact hni hm
      else
        .isTrue (.cons hm h)
    | .isFalse h =>
      .isFalse fun hn => by cases hn with | cons _ ht => exact h ht

/-- `Coqlib.list_norepet_app`. -/
theorem app {l1 l2 : List A} :
    ListNorepet (l1 ++ l2) ↔
      ListNorepet l1 ∧ ListNorepet l2 ∧ ListDisjoint l1 l2 := by
  induction l1 with
  | nil =>
    constructor
    · intro h; exact ⟨.nil, h, fun x y hx _ => by simp at hx⟩
    · intro ⟨_, h, _⟩; exact h
  | cons a l1 ih =>
    constructor
    · intro h
      cases h with
      | cons hni hnr =>
        obtain ⟨h1, h2, hd⟩ := ih.mp hnr
        refine ⟨.cons (fun hm => hni (List.mem_append.mpr (Or.inl hm))) h1,
                h2, ?_⟩
        intro x y hx hy
        rcases List.mem_cons.mp hx with rfl | hx'
        · intro he; subst he; exact hni (List.mem_append.mpr (Or.inr hy))
        · exact hd x y hx' hy
    · intro ⟨h1, h2, hd⟩
      cases h1 with
      | cons hna hn1 =>
        refine .cons ?_
          (ih.mpr ⟨hn1, h2,
            fun x y hx hy => hd x y (List.mem_cons_of_mem _ hx) hy⟩)
        intro hm
        rcases List.mem_append.mp hm with hm1 | hm2
        · exact hna hm1
        · exact hd a a (List.mem_cons_self ..) hm2 rfl

/-- `Coqlib.list_norepet_append`. -/
theorem append {l1 l2 : List A} (h1 : ListNorepet l1) (h2 : ListNorepet l2)
    (hd : ListDisjoint l1 l2) : ListNorepet (l1 ++ l2) :=
  app.mpr ⟨h1, h2, hd⟩

/-- `Coqlib.list_norepet_append_left`. -/
theorem append_left {l1 l2 : List A} (h : ListNorepet (l1 ++ l2)) :
    ListNorepet l1 :=
  (app.mp h).1

/-- `Coqlib.list_norepet_append_right`. -/
theorem append_right {l1 l2 : List A} (h : ListNorepet (l1 ++ l2)) :
    ListNorepet l2 :=
  (app.mp h).2.1

/-- `Coqlib.list_norepet_append_commut`. -/
theorem append_commut {a b : List A} (h : ListNorepet (a ++ b)) :
    ListNorepet (b ++ a) := by
  obtain ⟨h1, h2, hd⟩ := app.mp h
  exact app.mpr ⟨h2, h1, hd.symm⟩

/-- `Coqlib.list_map_norepet`. -/
theorem map {f : A → B} :
    ∀ {l : List A}, ListNorepet l →
      (∀ x y, x ∈ l → y ∈ l → x ≠ y → f x ≠ f y) →
      ListNorepet (l.map f) := by
  intro l h
  induction h with
  | nil => intro _; exact .nil
  | @cons hd tl hni _ ih =>
    intro hinj
    refine .cons ?_
      (ih fun x y hx hy =>
        hinj x y (List.mem_cons_of_mem _ hx) (List.mem_cons_of_mem _ hy))
    intro hm
    obtain ⟨x, hx, heq⟩ := List.mem_map.mp hm
    exact hinj hd x (List.mem_cons_self ..) (List.mem_cons_of_mem _ hx)
      (fun he => hni (by rw [he]; exact hx)) heq.symm

/-- `Coqlib.list_norepet_rev`. -/
theorem rev {l : List A} (h : ListNorepet l) : ListNorepet l.reverse := by
  induction h with
  | nil => exact .nil
  | @cons hd tl hni _ ih =>
    rw [List.reverse_cons]
    apply append_commut (a := [hd])
    exact .cons (fun hm => hni (List.mem_reverse.mp hm)) ih

end ListNorepet

end LCC
