/-
  LCC — Lean C Compiler
  Port of CompCert `common/Builtins0.v` — associating semantics to built-in
  functions, target-independently. Each target provides a `Builtins1` module
  (here `LCC/X86/Builtins1.lean`) listing the built-ins appropriate for the
  target; `common/Builtins.v` (`LCC/Common/Builtins.lean`) glues the two.

  Conventions and deviations:
  - Coq `Program Definition`'s subset-type coercion for `valxty` (e.g. the
    `BI_i16_bswap` obligation) becomes an explicit `⟨value, proof⟩` pair.
  - Coq's `Record builtin_sem` coercion `bs_sem :> list val -> option val`
    becomes a `CoeFun` instance, so `sem vargs` reads as in CompCert.
  - Coq `string` → `String`; `string_dec`/`signature_eq` → `decide` on the
    derived `DecidableEq` instances.
  - `Empty_set` → `Empty`, `unit` → `Unit`, `proj1_sig` → `Subtype.1`,
    `option_map` → `Option.map`, `List.rev` → `List.reverse`.
-/
import LCC.Common.Memdata

namespace LCC

open Typ Xtype

/-- Builtins0.v `val_opt_has_rettype`. -/
def val_opt_has_rettype (ov : Option Val) (t : Xtype) : Prop :=
  match ov with
  | some v => Val.has_rettype v t
  | none => True

/-- Builtins0.v `val_opt_inject`. -/
def val_opt_inject (j : Meminj) (ov ov' : Option Val) : Prop :=
  match ov, ov' with
  | none, _ => True
  | some v, some v' => Val.inject j v v'
  | _, none => False

/-- Builtins0.v `builtin_sem` (constructor `mkbuiltin`): the semantics of a
    built-in function is a partial function from lists of values to values.
    It must agree with the return type stated in the signature, and be
    compatible with value injections. -/
structure builtin_sem (tret : Xtype) : Type where
  mkbuiltin ::
  /-- `bs_sem`. -/
  bs_sem : List Val → Option Val
  /-- `bs_well_typed`. -/
  bs_well_typed : ∀ vl, val_opt_has_rettype (bs_sem vl) tret
  /-- `bs_inject`. -/
  bs_inject : ∀ (j : Meminj) (vl vl' : List Val),
    Val.inject_list j vl vl' → val_opt_inject j (bs_sem vl) (bs_sem vl')

/-- Coq's coercion `bs_sem :> list val -> option val`. -/
instance (tret : Xtype) :
    CoeFun (builtin_sem tret) (fun _ => List Val → Option Val) :=
  ⟨builtin_sem.bs_sem⟩

/-- Builtins0.v `mkbuiltin_v1t`: a total built-in of one value argument. -/
def mkbuiltin_v1t (tret : Xtype) (f : Val → Val)
    (WT : ∀ v1, Val.has_rettype (f v1) tret)
    (INJ : ∀ j v1 v1', Val.inject j v1 v1' → Val.inject j (f v1) (f v1')) :
    builtin_sem tret where
  bs_sem := fun vl => match vl with
    | [v1] => some (f v1)
    | _ => none
  bs_well_typed := by
    intro vl
    cases vl with
    | nil => exact True.intro
    | cons v1 vl =>
      cases vl with
      | nil => exact WT v1
      | cons _ _ => exact True.intro
  bs_inject := by
    intro j vl vl' hinj
    cases hinj with
    | inject_list_nil => exact True.intro
    | inject_list_cons h1 hl =>
      cases hl with
      | inject_list_nil => exact INJ j _ _ h1
      | inject_list_cons _ _ => exact True.intro

/-- Builtins0.v `mkbuiltin_v2t`: a total built-in of two value arguments. -/
def mkbuiltin_v2t (tret : Xtype) (f : Val → Val → Val)
    (WT : ∀ v1 v2, Val.has_rettype (f v1 v2) tret)
    (INJ : ∀ j v1 v1' v2 v2',
      Val.inject j v1 v1' → Val.inject j v2 v2' →
      Val.inject j (f v1 v2) (f v1' v2')) :
    builtin_sem tret where
  bs_sem := fun vl => match vl with
    | [v1, v2] => some (f v1 v2)
    | _ => none
  bs_well_typed := by
    intro vl
    cases vl with
    | nil => exact True.intro
    | cons v1 vl =>
      cases vl with
      | nil => exact True.intro
      | cons v2 vl =>
        cases vl with
        | nil => exact WT v1 v2
        | cons _ _ => exact True.intro
  bs_inject := by
    intro j vl vl' hinj
    cases hinj with
    | inject_list_nil => exact True.intro
    | inject_list_cons h1 hl =>
      cases hl with
      | inject_list_nil => exact True.intro
      | inject_list_cons h2 hl =>
        cases hl with
        | inject_list_nil => exact INJ j _ _ _ _ h1 h2
        | inject_list_cons _ _ => exact True.intro

/-- Builtins0.v `mkbuiltin_v3t`: a total built-in of three value
    arguments. -/
def mkbuiltin_v3t (tret : Xtype) (f : Val → Val → Val → Val)
    (WT : ∀ v1 v2 v3, Val.has_rettype (f v1 v2 v3) tret)
    (INJ : ∀ j v1 v1' v2 v2' v3 v3',
      Val.inject j v1 v1' → Val.inject j v2 v2' → Val.inject j v3 v3' →
      Val.inject j (f v1 v2 v3) (f v1' v2' v3')) :
    builtin_sem tret where
  bs_sem := fun vl => match vl with
    | [v1, v2, v3] => some (f v1 v2 v3)
    | _ => none
  bs_well_typed := by
    intro vl
    cases vl with
    | nil => exact True.intro
    | cons v1 vl =>
      cases vl with
      | nil => exact True.intro
      | cons v2 vl =>
        cases vl with
        | nil => exact True.intro
        | cons v3 vl =>
          cases vl with
          | nil => exact WT v1 v2 v3
          | cons _ _ => exact True.intro
  bs_inject := by
    intro j vl vl' hinj
    cases hinj with
    | inject_list_nil => exact True.intro
    | inject_list_cons h1 hl =>
      cases hl with
      | inject_list_nil => exact True.intro
      | inject_list_cons h2 hl =>
        cases hl with
        | inject_list_nil => exact True.intro
        | inject_list_cons h3 hl =>
          cases hl with
          | inject_list_nil => exact INJ j _ _ _ _ _ _ h1 h2 h3
          | inject_list_cons _ _ => exact True.intro

/-- Builtins0.v `mkbuiltin_v1p`: a partial built-in of one value
    argument. -/
def mkbuiltin_v1p (tret : Xtype) (f : Val → Option Val)
    (WT : ∀ v1, val_opt_has_rettype (f v1) tret)
    (INJ : ∀ j v1 v1',
      Val.inject j v1 v1' → val_opt_inject j (f v1) (f v1')) :
    builtin_sem tret where
  bs_sem := fun vl => match vl with
    | [v1] => f v1
    | _ => none
  bs_well_typed := by
    intro vl
    cases vl with
    | nil => exact True.intro
    | cons v1 vl =>
      cases vl with
      | nil => exact WT v1
      | cons _ _ => exact True.intro
  bs_inject := by
    intro j vl vl' hinj
    cases hinj with
    | inject_list_nil => exact True.intro
    | inject_list_cons h1 hl =>
      cases hl with
      | inject_list_nil => exact INJ j _ _ h1
      | inject_list_cons _ _ => exact True.intro

/-- Builtins0.v `mkbuiltin_v2p`: a partial built-in of two value
    arguments. -/
def mkbuiltin_v2p (tret : Xtype) (f : Val → Val → Option Val)
    (WT : ∀ v1 v2, val_opt_has_rettype (f v1 v2) tret)
    (INJ : ∀ j v1 v1' v2 v2',
      Val.inject j v1 v1' → Val.inject j v2 v2' →
      val_opt_inject j (f v1 v2) (f v1' v2')) :
    builtin_sem tret where
  bs_sem := fun vl => match vl with
    | [v1, v2] => f v1 v2
    | _ => none
  bs_well_typed := by
    intro vl
    cases vl with
    | nil => exact True.intro
    | cons v1 vl =>
      cases vl with
      | nil => exact True.intro
      | cons v2 vl =>
        cases vl with
        | nil => exact WT v1 v2
        | cons _ _ => exact True.intro
  bs_inject := by
    intro j vl vl' hinj
    cases hinj with
    | inject_list_nil => exact True.intro
    | inject_list_cons h1 hl =>
      cases hl with
      | inject_list_nil => exact True.intro
      | inject_list_cons h2 hl =>
        cases hl with
        | inject_list_nil => exact INJ j _ _ _ _ h1 h2
        | inject_list_cons _ _ => exact True.intro

/-! ### Numerical functions

  For numerical functions, involving only integers and floating-point
  numbers but no pointer values, the proofs of well-typedness and of
  compatibility with injections are automated (Builtins0.v lemmas
  `inj_num_*`/`proj_num_*` below). -/

/-- Builtins0.v `valty`: mapping from syntactic types (`Tint`, `Tfloat`,
    etc) to semantic types. -/
def valty : Typ → Type
  | .Tint => Int32
  | .Tlong => Int64
  | .Tfloat => Float
  | .Tsingle => Float32'
  | .Tany32 | .Tany64 => Empty  -- no clear semantic meaning

/-- Builtins0.v `valxty`. -/
def valxty : Xtype → Type
  | .Xbool => { n : Int32 // n = I32.zero ∨ n = I32.one }
  | .Xint8signed => { n : Int32 // n = I32.sign_ext 8 n }
  | .Xint8unsigned => { n : Int32 // n = I32.zero_ext 8 n }
  | .Xint16signed => { n : Int32 // n = I32.sign_ext 16 n }
  | .Xint16unsigned => { n : Int32 // n = I32.zero_ext 16 n }
  | .Xint => Int32
  | .Xlong => Int64
  | .Xfloat => Float
  | .Xsingle => Float32'
  | .Xptr => Empty    -- not a number
  | .Xany32 => Empty  -- not a number
  | .Xany64 => Empty  -- not a number
  | .Xvoid => Unit

/-- Builtins0.v `inj_num`: injection from the numerical type `valxty t` to
    the value type `Val`. -/
def inj_num : (t : Xtype) → valxty t → Val
  | .Xbool, n => Vint n.1
  | .Xint8signed, n => Vint n.1
  | .Xint8unsigned, n => Vint n.1
  | .Xint16signed, n => Vint n.1
  | .Xint16unsigned, n => Vint n.1
  | .Xint, n => Vint n
  | .Xlong, n => Vlong n
  | .Xfloat, f => Vfloat f
  | .Xsingle, f => Vsingle f
  | .Xptr, _ => Vundef
  | .Xany32, _ => Vundef
  | .Xany64, _ => Vundef
  | .Xvoid, _ => Vundef

/-- Builtins0.v `proj_num`: project a value to the numerical type
    `valty t`, calling `k1` on success and returning `k0` otherwise. -/
def proj_num {A : Type} (t : Typ) (k0 : A) (v : Val) : (valty t → A) → A :=
  match t with
  | .Tint => fun k1 => match v with | Vint n => k1 n | _ => k0
  | .Tlong => fun k1 => match v with | Vlong n => k1 n | _ => k0
  | .Tfloat => fun k1 => match v with | Vfloat n => k1 n | _ => k0
  | .Tsingle => fun k1 => match v with | Vsingle n => k1 n | _ => k0
  | .Tany32 | .Tany64 => fun _ => k0

/-- Builtins0.v `inj_num_wt`. -/
theorem inj_num_wt (t : Xtype) (x : valxty t) :
    Val.has_rettype (inj_num t x) t := by
  cases t with
  | Xbool => exact x.2
  | Xint8signed => exact x.2
  | Xint8unsigned => exact x.2
  | Xint16signed => exact x.2
  | Xint16unsigned => exact x.2
  | Xint => exact True.intro
  | Xlong => exact True.intro
  | Xfloat => exact True.intro
  | Xsingle => exact True.intro
  | Xptr => exact x.elim
  | Xany32 => exact x.elim
  | Xany64 => exact x.elim
  | Xvoid => exact True.intro

/-- Builtins0.v `inj_num_inject`. -/
theorem inj_num_inject (j : Meminj) (t : Xtype) (x : valxty t) :
    Val.inject j (inj_num t x) (inj_num t x) := by
  cases t <;> first
    | exact x.elim
    | constructor

/-- Builtins0.v `inj_num_opt_wt`. -/
theorem inj_num_opt_wt (t : Xtype) (x : Option (valxty t)) :
    val_opt_has_rettype (x.map (inj_num t)) t := by
  cases x with
  | none => exact True.intro
  | some x => exact inj_num_wt t x

/-- Builtins0.v `inj_num_opt_inject`. -/
theorem inj_num_opt_inject (j : Meminj) (t : Xtype) (x : Option (valxty t)) :
    val_opt_inject j (x.map (inj_num t)) (x.map (inj_num t)) := by
  cases x with
  | none => exact True.intro
  | some x => exact inj_num_inject j t x

/-- Builtins0.v `proj_num_wt`. -/
theorem proj_num_wt (tres : Xtype) (t : Typ) (k1 : valty t → Val) (v : Val)
    (h : ∀ x, Val.has_rettype (k1 x) tres) :
    Val.has_rettype (proj_num t Vundef v k1) tres := by
  have U : Val.has_rettype Vundef tres := by cases tres <;> exact True.intro
  cases t <;> cases v <;> first
    | exact U
    | exact h _

/-- Builtins0.v `proj_num_inject`. -/
theorem proj_num_inject (j : Meminj) (t : Typ) (k1 k1' : valty t → Val)
    (v v' : Val) (hk : ∀ x, Val.inject j (k1 x) (k1' x))
    (hv : Val.inject j v v') :
    Val.inject j (proj_num t Vundef v k1) (proj_num t Vundef v' k1') := by
  cases t <;> cases hv <;> first
    | exact hk _
    | exact .val_inject_undef _

/-- Builtins0.v `proj_num_opt_wt`. -/
theorem proj_num_opt_wt (tres : Xtype) (t : Typ) (k0 : Option Val)
    (k1 : valty t → Option Val) (v : Val)
    (hk0 : k0 = none ∨ k0 = some Vundef)
    (hk1 : ∀ x, val_opt_has_rettype (k1 x) tres) :
    val_opt_has_rettype (proj_num t k0 v k1) tres := by
  have H : val_opt_has_rettype k0 tres := by
    rcases hk0 with h | h
    · subst h; exact True.intro
    · subst h; show Val.has_rettype Vundef tres
      cases tres <;> exact True.intro
  cases t <;> cases v <;> first
    | exact H
    | exact hk1 _

/-- Builtins0.v `proj_num_opt_inject`. -/
theorem proj_num_opt_inject (j : Meminj) (k0 : Option Val) (t : Typ)
    (k1 k1' : valty t → Option Val) (v v' : Val)
    (hk0 : ∀ ov, val_opt_inject j k0 ov)
    (hk1 : ∀ x, val_opt_inject j (k1 x) (k1' x))
    (hv : Val.inject j v v') :
    val_opt_inject j (proj_num t k0 v k1) (proj_num t k0 v' k1') := by
  cases t <;> cases hv <;> first
    | exact hk1 _
    | exact hk0 _

/-- Builtins0.v `mkbuiltin_n1t`: a total built-in of one number. -/
def mkbuiltin_n1t (targ1 : Typ) (tres : Xtype)
    (f : valty targ1 → valxty tres) : builtin_sem tres :=
  mkbuiltin_v1t tres
    (fun v1 => proj_num targ1 Vundef v1 (fun x => inj_num tres (f x)))
    (fun v1 => proj_num_wt tres targ1 _ v1 (fun x => inj_num_wt tres (f x)))
    (fun j v1 v1' h =>
      proj_num_inject j targ1 _ _ v1 v1'
        (fun x => inj_num_inject j tres (f x)) h)

/-- Builtins0.v `mkbuiltin_n2t`: a total built-in of two numbers. -/
def mkbuiltin_n2t (targ1 targ2 : Typ) (tres : Xtype)
    (f : valty targ1 → valty targ2 → valxty tres) : builtin_sem tres :=
  mkbuiltin_v2t tres
    (fun v1 v2 =>
      proj_num targ1 Vundef v1 (fun x1 =>
      proj_num targ2 Vundef v2 (fun x2 => inj_num tres (f x1 x2))))
    (fun v1 v2 =>
      proj_num_wt tres targ1 _ v1 (fun x1 =>
      proj_num_wt tres targ2 _ v2 (fun x2 => inj_num_wt tres (f x1 x2))))
    (fun j v1 v1' v2 v2' h1 h2 =>
      proj_num_inject j targ1 _ _ v1 v1'
        (fun x1 => proj_num_inject j targ2 _ _ v2 v2'
          (fun x2 => inj_num_inject j tres (f x1 x2)) h2) h1)

/-- Builtins0.v `mkbuiltin_n3t`: a total built-in of three numbers. -/
def mkbuiltin_n3t (targ1 targ2 targ3 : Typ) (tres : Xtype)
    (f : valty targ1 → valty targ2 → valty targ3 → valxty tres) :
    builtin_sem tres :=
  mkbuiltin_v3t tres
    (fun v1 v2 v3 =>
      proj_num targ1 Vundef v1 (fun x1 =>
      proj_num targ2 Vundef v2 (fun x2 =>
      proj_num targ3 Vundef v3 (fun x3 => inj_num tres (f x1 x2 x3)))))
    (fun v1 v2 v3 =>
      proj_num_wt tres targ1 _ v1 (fun x1 =>
      proj_num_wt tres targ2 _ v2 (fun x2 =>
      proj_num_wt tres targ3 _ v3 (fun x3 => inj_num_wt tres (f x1 x2 x3)))))
    (fun j v1 v1' v2 v2' v3 v3' h1 h2 h3 =>
      proj_num_inject j targ1 _ _ v1 v1'
        (fun x1 => proj_num_inject j targ2 _ _ v2 v2'
          (fun x2 => proj_num_inject j targ3 _ _ v3 v3'
            (fun x3 => inj_num_inject j tres (f x1 x2 x3)) h3) h2) h1)

/-- Builtins0.v `mkbuiltin_n1p`: a partial built-in of one number. -/
def mkbuiltin_n1p (targ1 : Typ) (tres : Xtype)
    (f : valty targ1 → Option (valxty tres)) : builtin_sem tres :=
  mkbuiltin_v1p tres
    (fun v1 => proj_num targ1 none v1 (fun x => (f x).map (inj_num tres)))
    (fun v1 => proj_num_opt_wt tres targ1 none _ v1 (Or.inl rfl)
      (fun x => inj_num_opt_wt tres (f x)))
    (fun j v1 v1' h =>
      proj_num_opt_inject j none targ1 _ _ v1 v1'
        (fun _ => True.intro)
        (fun x => inj_num_opt_inject j tres (f x)) h)

/-- Builtins0.v `mkbuiltin_n2p`: a partial built-in of two numbers. -/
def mkbuiltin_n2p (targ1 targ2 : Typ) (tres : Xtype)
    (f : valty targ1 → valty targ2 → Option (valxty tres)) :
    builtin_sem tres :=
  mkbuiltin_v2p tres
    (fun v1 v2 =>
      proj_num targ1 none v1 (fun x1 =>
      proj_num targ2 none v2 (fun x2 => (f x1 x2).map (inj_num tres))))
    (fun v1 v2 =>
      proj_num_opt_wt tres targ1 none _ v1 (Or.inl rfl) (fun x1 =>
      proj_num_opt_wt tres targ2 none _ v2 (Or.inl rfl) (fun x2 =>
        inj_num_opt_wt tres (f x1 x2))))
    (fun j v1 v1' v2 v2' h1 h2 =>
      proj_num_opt_inject j none targ1 _ _ v1 v1' (fun _ => True.intro)
        (fun x1 => proj_num_opt_inject j none targ2 _ _ v2 v2'
          (fun _ => True.intro)
          (fun x2 => inj_num_opt_inject j tres (f x1 x2)) h2) h1)

/-! ### Looking up builtins by name and signature -/

/-- Builtins0.v `lookup_builtin` (Section LOOKUP; `sig_of` is the section
    variable). -/
def lookup_builtin {A : Type} (sig_of : A → Signature) (name : String)
    (sg : Signature) : List (String × A) → Option A
  | [] => none
  | (n, b) :: l =>
      if name = n ∧ sg = sig_of b then some b
      else lookup_builtin sig_of name sg l

/-- Builtins0.v `lookup_builtin_sig`. -/
theorem lookup_builtin_sig {A : Type} (sig_of : A → Signature) (name : String)
    (sg : Signature) (b : A) (l : List (String × A))
    (h : lookup_builtin sig_of name sg l = some b) : sig_of b = sg := by
  induction l with
  | nil =>
    simp only [lookup_builtin] at h
    cases h
  | cons hd tl ih =>
    obtain ⟨n, b'⟩ := hd
    simp only [lookup_builtin] at h
    split at h
    · rename_i hcond
      cases h
      exact hcond.2.symm
    · exact ih h

/-! ### The standard, platform-independent built-ins -/

/-- Builtins0.v `standard_builtin`. `eq_standard_builtin` is the derived
    `DecidableEq` instance. -/
inductive standard_builtin : Type where
  | BI_select (t : Typ)
  | BI_fabs
  | BI_fabsf
  | BI_fsqrt
  | BI_negl
  | BI_addl
  | BI_subl
  | BI_mull
  | BI_i16_bswap
  | BI_i32_bswap
  | BI_i64_bswap
  | BI_unreachable
  | BI_i64_umulh
  | BI_i64_smulh
  | BI_i64_sdiv
  | BI_i64_udiv
  | BI_i64_smod
  | BI_i64_umod
  | BI_i64_shl
  | BI_i64_shr
  | BI_i64_sar
  | BI_i64_dtos
  | BI_i64_dtou
  | BI_i64_stod
  | BI_i64_utod
  | BI_i64_stof
  | BI_i64_utof
  deriving DecidableEq

/-- Builtins0.v `standard_builtin_table`. -/
def standard_builtin_table : List (String × standard_builtin) :=
  [ ("__builtin_sel", .BI_select .Tint)
  , ("__builtin_sel", .BI_select .Tlong)
  , ("__builtin_sel", .BI_select .Tfloat)
  , ("__builtin_sel", .BI_select .Tsingle)
  , ("__builtin_fabs", .BI_fabs)
  , ("__builtin_fabsf", .BI_fabsf)
  , ("__builtin_fsqrt", .BI_fsqrt)
  , ("__builtin_sqrt", .BI_fsqrt)
  , ("__builtin_negl", .BI_negl)
  , ("__builtin_addl", .BI_addl)
  , ("__builtin_subl", .BI_subl)
  , ("__builtin_mull", .BI_mull)
  , ("__builtin_bswap16", .BI_i16_bswap)
  , ("__builtin_bswap", .BI_i32_bswap)
  , ("__builtin_bswap32", .BI_i32_bswap)
  , ("__builtin_bswap64", .BI_i64_bswap)
  , ("__builtin_unreachable", .BI_unreachable)
  , ("__compcert_i64_umulh", .BI_i64_umulh)
  , ("__compcert_i64_smulh", .BI_i64_smulh)
  , ("__compcert_i64_sdiv", .BI_i64_sdiv)
  , ("__compcert_i64_udiv", .BI_i64_udiv)
  , ("__compcert_i64_smod", .BI_i64_smod)
  , ("__compcert_i64_umod", .BI_i64_umod)
  , ("__compcert_i64_shl", .BI_i64_shl)
  , ("__compcert_i64_shr", .BI_i64_shr)
  , ("__compcert_i64_sar", .BI_i64_sar)
  , ("__compcert_i64_dtos", .BI_i64_dtos)
  , ("__compcert_i64_dtou", .BI_i64_dtou)
  , ("__compcert_i64_stod", .BI_i64_stod)
  , ("__compcert_i64_utod", .BI_i64_utod)
  , ("__compcert_i64_stof", .BI_i64_stof)
  , ("__compcert_i64_utof", .BI_i64_utof)
  ]

/-- Builtins0.v `standard_builtin_sig`. (The `asttyp_scope` notation
    `[args ---> res]` is spelled out with `mksignature`.) -/
def standard_builtin_sig (b : standard_builtin) : Signature :=
  match b with
  | .BI_select t =>
      let t' := inj_type t
      ⟨[Xint, t', t'], t', cc_default⟩
  | .BI_fabs | .BI_fsqrt =>
      ⟨[Xfloat], Xfloat, cc_default⟩
  | .BI_fabsf =>
      ⟨[Xsingle], Xsingle, cc_default⟩
  | .BI_negl =>
      ⟨[Xlong], Xlong, cc_default⟩
  | .BI_addl | .BI_subl | .BI_i64_umulh | .BI_i64_smulh
  | .BI_i64_sdiv | .BI_i64_udiv | .BI_i64_smod | .BI_i64_umod =>
      ⟨[Xlong, Xlong], Xlong, cc_default⟩
  | .BI_mull =>
      ⟨[Xint, Xint], Xlong, cc_default⟩
  | .BI_i32_bswap =>
      ⟨[Xint], Xint, cc_default⟩
  | .BI_i64_bswap =>
      ⟨[Xlong], Xlong, cc_default⟩
  | .BI_i16_bswap =>
      ⟨[Xint16unsigned], Xint16unsigned, cc_default⟩
  | .BI_unreachable =>
      ⟨[], Xvoid, cc_default⟩
  | .BI_i64_shl | .BI_i64_shr | .BI_i64_sar =>
      ⟨[Xlong, Xint], Xlong, cc_default⟩
  | .BI_i64_dtos | .BI_i64_dtou =>
      ⟨[Xfloat], Xlong, cc_default⟩
  | .BI_i64_stod | .BI_i64_utod =>
      ⟨[Xlong], Xfloat, cc_default⟩
  | .BI_i64_stof | .BI_i64_utof =>
      ⟨[Xlong], Xsingle, cc_default⟩

/-- Helper for the `BI_i64_sdiv`/`_udiv`/`_smod`/`_umod` well-typedness
    obligations of Builtins0.v `standard_builtin_sem`: partial 64-bit
    operations only ever return `none` or `Vlong`, hence `Xlong`. -/
private theorem has_rettype_xlong_opt_if (guard : Bool) (r : Int64) :
    val_opt_has_rettype (if guard then none else some (Vlong r)) Xlong := by
  cases guard <;> exact True.intro

/-- Helper for the `BI_i64_sdiv`/`_udiv`/`_smod`/`_umod` injection
    obligations of Builtins0.v `standard_builtin_sem`. -/
private theorem val_opt_inject_if (j : Meminj) (guard : Bool) (r : Int64) :
    val_opt_inject j (if guard then none else some (Vlong r))
                     (if guard then none else some (Vlong r)) := by
  cases guard
  · exact Val.inject.inject_long r
  · exact True.intro

/-- Helper for the `BI_i64_shl`/`_shr`/`_sar` well-typedness obligations of
    Builtins0.v `standard_builtin_sem`. -/
private theorem has_rettype_xlong_if (guard : Bool) (r : Int64) :
    Val.has_rettype (if guard then Vlong r else Vundef) Xlong := by
  cases guard <;> exact True.intro

/-- Helper for the `BI_i64_shl`/`_shr`/`_sar` injection obligations of
    Builtins0.v `standard_builtin_sem`. -/
private theorem inject_xlong_if (j : Meminj) (guard : Bool) (r : Int64) :
    Val.inject j (if guard then Vlong r else Vundef)
                 (if guard then Vlong r else Vundef) := by
  cases guard
  · exact .val_inject_undef _
  · exact .inject_long _

/-- `Int.zero_ext 16` after `Int.repr` is the identity on 16-bit unsigned
    values (the arithmetic core of `BI_i16_bswap`'s first
    `Next Obligation` in Builtins0.v, there proved via
    `Int.eqm_samerepr`/`Zbits.Zzero_ext_mod`). -/
theorem I32.zero_ext_16_repr_of_lt (x : Int) (h0 : 0 ≤ x) (h : x < 65536) :
    I32.repr x = I32.zero_ext 16 (I32.repr x) := by
  have h2 : x ≤ I32.max_unsigned := by
    show x ≤ 4294967295
    omega
  have hmod : x % (2 : Int) ^ (16 : Nat) = x := by
    rw [show (2 : Int) ^ (16 : Nat) = 65536 from by decide]
    exact Int.emod_eq_of_lt h0 h
  rw [← I32.repr_unsigned (I32.zero_ext 16 (I32.repr x))]
  congr 1
  rw [I32.zero_ext_mod, I32.unsigned_repr x h0 h2]
  exact hmod.symm

/-- Range of a byte-reversal (`rev` + `encode_int` + `decode_int`); the
    `int_of_bytes_range` part of `BI_i16_bswap`'s first `Next Obligation`
    in Builtins0.v. -/
theorem decode_int_rev_encode_int_range (sz : Nat) (u : Int) :
    0 ≤ decode_int (encode_int sz u).reverse
    ∧ decode_int (encode_int sz u).reverse < 2 ^ (sz * 8) := by
  have hlen : ((encode_int sz u).reverse).length = sz := by
    rw [List.length_reverse, encode_int_length]
  have hr := int_of_bytes_range (rev_if_be ((encode_int sz u).reverse))
  rw [rev_if_be_length, hlen] at hr
  exact hr

/-- Builtins0.v `standard_builtin_sem`. Coq's `Program Definition`
    obligations are discharged inline: the `BI_select` well-typedness /
    injection pair, the `Val.addl`/`subl`/`mull'` pairs, the
    `BI_i16_bswap` subset-type proof (see `I32.zero_ext_16_repr_of_lt`),
    and the `Val.divls`/`modls`/`divlu`/`modlu`/`shll`/`shrl`/`shrlu`
    pairs (see the `*_if` helpers above). -/
def standard_builtin_sem (b : standard_builtin) :
    builtin_sem (standard_builtin_sig b).sig_res :=
  match b with
  | .BI_select t =>
    builtin_sem.mkbuiltin (tret := inj_type t)
      (fun vargs => match vargs with
        | [Vint n, v1, v2] =>
            some (Val.normalize (if I32.eq n I32.zero then v2 else v1) t)
        | _ => none)
      (by
        intro vl
        cases vl with
        | nil => exact True.intro
        | cons v0 vl =>
          cases v0 <;> try exact True.intro
          case Vint n =>
            cases vl with
            | nil => exact True.intro
            | cons v1 vl =>
              cases vl with
              | nil => exact True.intro
              | cons v2 vl =>
                cases vl with
                | nil => exact Val.has_inj_type _ _ (Val.normalize_type _ _)
                | cons _ _ => exact True.intro)
      (by
        intro j vl vl' hinj
        cases hinj with
        | inject_list_nil => exact True.intro
        | inject_list_cons h0 hl =>
          cases h0 <;> try exact True.intro
          case inject_int n =>
            cases hl with
            | inject_list_nil => exact True.intro
            | inject_list_cons h1 hl2 =>
              cases hl2 with
              | inject_list_nil => exact True.intro
              | inject_list_cons h2 hl3 =>
                cases hl3 with
                | inject_list_nil =>
                  apply Val.normalize_inject
                  cases I32.eq n I32.zero
                  · exact h1
                  · exact h2
                | inject_list_cons _ _ => exact True.intro)
  | .BI_fabs => mkbuiltin_n1t Tfloat Xfloat Float.abs
  | .BI_fabsf => mkbuiltin_n1t Tsingle Xsingle Float32'.abs
  | .BI_fsqrt => mkbuiltin_n1t Tfloat Xfloat Float.sqrt
  | .BI_negl => mkbuiltin_n1t Tlong Xlong I64.neg
  | .BI_addl =>
    mkbuiltin_v2t Xlong Val.addl
      (by intro v1 v2; cases v1 <;> cases v2 <;> trivial)
      (fun j _ _ _ _ h1 h2 => Val.addl_inject j _ _ _ _ h1 h2)
  | .BI_subl =>
    mkbuiltin_v2t Xlong Val.subl
      (by
        intro v1 v2
        cases v1 <;> cases v2 <;> try trivial
        case Vptr.Vptr b1 o1 b2 o2 =>
          show Val.has_rettype
            (if b1 = b2 then Vlong (POfs.to_int64 (POfs.sub o1 o2))
             else Vundef) Xlong
          split <;> trivial)
      (fun j _ _ _ _ h1 h2 => Val.subl_inject j _ _ _ _ h1 h2)
  | .BI_mull =>
    mkbuiltin_v2t Xlong Val.mull'
      (by intro v1 v2; cases v1 <;> cases v2 <;> exact True.intro)
      (by
        intro j v1 v1' v2 v2' h1 h2
        cases h1 <;> cases h2 <;> first
          | exact Val.inject.inject_long _
          | exact Val.inject.val_inject_undef _)
  | .BI_i16_bswap =>
    mkbuiltin_n1t Tint Xint16unsigned (fun n =>
      ⟨I32.repr (decode_int (encode_int 2 (I32.unsigned n)).reverse),
       I32.zero_ext_16_repr_of_lt _
         (decode_int_rev_encode_int_range 2 (I32.unsigned n)).1
         (decode_int_rev_encode_int_range 2 (I32.unsigned n)).2⟩)
  | .BI_i32_bswap =>
    mkbuiltin_n1t Tint Xint
      (fun n => I32.repr (decode_int (encode_int 4 (I32.unsigned n)).reverse))
  | .BI_i64_bswap =>
    mkbuiltin_n1t Tlong Xlong
      (fun n => I64.repr (decode_int (encode_int 8 (I64.unsigned n)).reverse))
  | .BI_unreachable =>
    builtin_sem.mkbuiltin (tret := Xvoid) (fun _ => none)
      (fun _ => True.intro)
      (fun _ _ _ _ => True.intro)
  | .BI_i64_umulh => mkbuiltin_n2t Tlong Tlong Xlong I64.mulhu
  | .BI_i64_smulh => mkbuiltin_n2t Tlong Tlong Xlong I64.mulhs
  | .BI_i64_sdiv =>
    mkbuiltin_v2p Xlong Val.divls
      (by
        intro v1 v2
        cases v1 <;> cases v2 <;> try exact True.intro
        case Vlong.Vlong n1 n2 => exact has_rettype_xlong_opt_if _ _)
      (by
        intro j v1 v1' v2 v2' h1 h2
        cases h1 <;> try exact True.intro
        case inject_long n1 =>
          cases h2 <;> try exact True.intro
          case inject_long n2 => exact val_opt_inject_if _ _ _)
  | .BI_i64_udiv =>
    mkbuiltin_v2p Xlong Val.divlu
      (by
        intro v1 v2
        cases v1 <;> cases v2 <;> try exact True.intro
        case Vlong.Vlong n1 n2 => exact has_rettype_xlong_opt_if _ _)
      (by
        intro j v1 v1' v2 v2' h1 h2
        cases h1 <;> try exact True.intro
        case inject_long n1 =>
          cases h2 <;> try exact True.intro
          case inject_long n2 => exact val_opt_inject_if _ _ _)
  | .BI_i64_smod =>
    mkbuiltin_v2p Xlong Val.modls
      (by
        intro v1 v2
        cases v1 <;> cases v2 <;> try exact True.intro
        case Vlong.Vlong n1 n2 => exact has_rettype_xlong_opt_if _ _)
      (by
        intro j v1 v1' v2 v2' h1 h2
        cases h1 <;> try exact True.intro
        case inject_long n1 =>
          cases h2 <;> try exact True.intro
          case inject_long n2 => exact val_opt_inject_if _ _ _)
  | .BI_i64_umod =>
    mkbuiltin_v2p Xlong Val.modlu
      (by
        intro v1 v2
        cases v1 <;> cases v2 <;> try exact True.intro
        case Vlong.Vlong n1 n2 => exact has_rettype_xlong_opt_if _ _)
      (by
        intro j v1 v1' v2 v2' h1 h2
        cases h1 <;> try exact True.intro
        case inject_long n1 =>
          cases h2 <;> try exact True.intro
          case inject_long n2 => exact val_opt_inject_if _ _ _)
  | .BI_i64_shl =>
    mkbuiltin_v2t Xlong Val.shll
      (by
        intro v1 v2
        cases v1 <;> cases v2 <;> try exact True.intro
        case Vlong.Vint n1 n2 => exact has_rettype_xlong_if _ _)
      (by
        intro j v1 v1' v2 v2' h1 h2
        cases h1 <;> try exact Val.inject.val_inject_undef _
        case inject_long n1 =>
          cases h2 <;> try exact Val.inject.val_inject_undef _
          case inject_int n2 => exact inject_xlong_if _ _ _)
  | .BI_i64_shr =>
    mkbuiltin_v2t Xlong Val.shrlu
      (by
        intro v1 v2
        cases v1 <;> cases v2 <;> try exact True.intro
        case Vlong.Vint n1 n2 => exact has_rettype_xlong_if _ _)
      (by
        intro j v1 v1' v2 v2' h1 h2
        cases h1 <;> try exact Val.inject.val_inject_undef _
        case inject_long n1 =>
          cases h2 <;> try exact Val.inject.val_inject_undef _
          case inject_int n2 => exact inject_xlong_if _ _ _)
  | .BI_i64_sar =>
    mkbuiltin_v2t Xlong Val.shrl
      (by
        intro v1 v2
        cases v1 <;> cases v2 <;> try exact True.intro
        case Vlong.Vint n1 n2 => exact has_rettype_xlong_if _ _)
      (by
        intro j v1 v1' v2 v2' h1 h2
        cases h1 <;> try exact Val.inject.val_inject_undef _
        case inject_long n1 =>
          cases h2 <;> try exact Val.inject.val_inject_undef _
          case inject_int n2 => exact inject_xlong_if _ _ _)
  | .BI_i64_dtos => mkbuiltin_n1p Tfloat Xlong Float.to_long
  | .BI_i64_dtou => mkbuiltin_n1p Tfloat Xlong Float.to_longu
  | .BI_i64_stod => mkbuiltin_n1t Tlong Xfloat Float.of_long
  | .BI_i64_utod => mkbuiltin_n1t Tlong Xfloat Float.of_longu
  | .BI_i64_stof => mkbuiltin_n1t Tlong Xsingle Float32'.of_long
  | .BI_i64_utof => mkbuiltin_n1t Tlong Xsingle Float32'.of_longu

end LCC
