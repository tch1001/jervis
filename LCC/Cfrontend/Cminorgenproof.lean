/-
  LCC — Lean C Compiler
  Port of CompCert `cfrontend/Cminorgenproof.v`.
-/
import LCC.Cfrontend.Cminorgen

namespace LCC
namespace Cminorgenproof

open Cminorgen

/-- `Cminorgenproof.match_prog`. -/
def match_prog (prog : Csharpminor.program) (tprog : Cminor.program) : Prop :=
  match_program
    (fun _ f tf => Cminorgen.transl_fundef f = .ok tf)
    Eq prog tprog

/-- `Cminorgenproof.transf_program_match`. -/
theorem transf_program_match {prog : Csharpminor.program}
    {tprog : Cminor.program}
    (htrans : Cminorgen.transl_program prog = .ok tprog) :
    match_prog prog tprog := by
  exact match_transform_partial_program Cminorgen.transl_fundef prog tprog
    htrans

section Translation

variable (prog : Csharpminor.program) (tprog : Cminor.program)
variable (TRANSL : match_prog prog tprog)
include TRANSL

private abbrev ge := Genv.globalenv prog
private abbrev tge := Genv.globalenv tprog

/-- `Cminorgenproof.symbols_preserved`. -/
theorem symbols_preserved (id : Ident) :
    Genv.find_symbol (tge tprog) id = Genv.find_symbol (ge prog) id :=
  Genv.find_symbol_transf_partial Cminorgen.transl_fundef TRANSL id

/-- `Cminorgenproof.senv_preserved`. -/
theorem senv_preserved :
    Senv.equiv (Genv.to_senv (ge prog)) (Genv.to_senv (tge tprog)) :=
  Genv.senv_transf_partial Cminorgen.transl_fundef TRANSL

/-- `Cminorgenproof.function_ptr_translated`. -/
theorem function_ptr_translated {b : Block} {f : Csharpminor.fundef}
    (hfind : Genv.find_funct_ptr (ge prog) b = some f) :
    ∃ tf, Genv.find_funct_ptr (tge tprog) b = some tf ∧
      Cminorgen.transl_fundef f = .ok tf :=
  Genv.find_funct_ptr_transf_partial Cminorgen.transl_fundef TRANSL hfind

/-- `Cminorgenproof.functions_translated`. -/
theorem functions_translated {v : Val} {f : Csharpminor.fundef}
    (hfind : Genv.find_funct (ge prog) v = some f) :
    ∃ tf, Genv.find_funct (tge tprog) v = some tf ∧
      Cminorgen.transl_fundef f = .ok tf :=
  Genv.find_funct_transf_partial Cminorgen.transl_fundef TRANSL hfind

omit TRANSL in
/-- `Cminorgenproof.sig_preserved_body`. -/
theorem sig_preserved_body {f : Csharpminor.Function} {tf : Cminor.Function}
    {cenv : compilenv} {size : Int}
    (htrans : transl_funbody cenv size f = .ok tf) :
    tf.fn_sig = f.fn_sig := by
  unfold transl_funbody at htrans
  cases hbody : transl_stmt cenv [] f.fn_body with
  | error msg => simp [hbody] at htrans
  | ok body =>
      simp only [hbody, Res.bind_def, Res.bind] at htrans
      cases htrans
      rfl

omit TRANSL in
/-- `Cminorgenproof.sig_preserved`. -/
theorem sig_preserved {f : Csharpminor.fundef} {tf : Cminor.fundef}
    (htrans : transl_fundef f = .ok tf) :
    Cminor.funsig tf = Csharpminor.funsig f := by
  cases f with
  | External ef =>
      simp [transl_fundef, transf_partial_fundef] at htrans
      cases htrans
      rfl
  | Internal fn =>
      simp only [transl_fundef, transf_partial_fundef] at htrans
      cases hfn : transl_function fn with
      | error msg => simp [hfn] at htrans
      | ok tfn =>
          simp only [hfn, Res.bind_def, Res.bind] at htrans
          cases htrans
          change tfn.fn_sig = fn.fn_sig
          unfold transl_function at hfn
          cases henv : build_compilenv fn with
          | mk cenv size =>
              simp only [henv] at hfn
              split at hfn
              · exact sig_preserved_body hfn
              · simp at hfn

/-! ## Derived properties of memory operations -/

omit TRANSL in
/-- `Cminorgenproof.load_freelist`. -/
theorem load_freelist {fbl : List (Block × Int × Int)}
    {chunk : MemoryChunk} {m : Mem} {b : Block} {ofs : Int} {m' : Mem}
    (hblocks : ∀ b' lo hi, (b', lo, hi) ∈ fbl → b' ≠ b)
    (hfree : Mem.free_list m fbl = some m') :
    Mem.load chunk m' b ofs = Mem.load chunk m b ofs := by
  induction fbl generalizing m with
  | nil =>
      simp [Mem.free_list] at hfree
      subst m'
      rfl
  | cons range ranges ih =>
      rcases range with ⟨b', lo, hi⟩
      simp only [Mem.free_list] at hfree
      cases hhead : Mem.free m b' lo hi with
      | none => simp [hhead] at hfree
      | some m₁ =>
          have htail : Mem.free_list m₁ ranges = some m' := by
            simpa [hhead] using hfree
          rw [ih (fun block low high hmem =>
            hblocks block low high (List.mem_cons_of_mem _ hmem)) htail]
          exact Mem.load_free m b' lo hi m₁ hhead chunk b ofs
            (Or.inl (Ne.symm (hblocks b' lo hi (by simp))))

omit TRANSL in
/-- `Cminorgenproof.perm_freelist`. -/
theorem perm_freelist {fbl : List (Block × Int × Int)}
    {m m' : Mem} {b : Block} {ofs : Int} {k : PermKind}
    {p : Permission} (hfree : Mem.free_list m fbl = some m')
    (hperm : Mem.perm m' b ofs k p) : Mem.perm m b ofs k p :=
  (Mem.perm_free_list hfree hperm).1

omit TRANSL in
/-- `Cminorgenproof.nextblock_freelist`. -/
theorem nextblock_freelist {fbl : List (Block × Int × Int)}
    {m m' : Mem} (hfree : Mem.free_list m fbl = some m') :
    m'.nextblock = m.nextblock := by
  induction fbl generalizing m with
  | nil =>
      simp [Mem.free_list] at hfree
      subst m'
      rfl
  | cons range ranges ih =>
      rcases range with ⟨b, lo, hi⟩
      simp only [Mem.free_list] at hfree
      cases hhead : Mem.free m b lo hi with
      | none => simp [hhead] at hfree
      | some m₁ =>
          have htail : Mem.free_list m₁ ranges = some m' := by
            simpa [hhead] using hfree
          exact (ih htail).trans (Mem.nextblock_free m b lo hi m₁ hhead)

omit TRANSL in
/-- `Cminorgenproof.free_list_freeable`. -/
theorem free_list_freeable {ranges : List (Block × Int × Int)}
    {m m' : Mem} (hfree : Mem.free_list m ranges = some m')
    {b : Block} {lo hi : Int} (hmem : (b, lo, hi) ∈ ranges) :
    Mem.range_perm m b lo hi .Cur .Freeable := by
  induction ranges generalizing m with
  | nil => simp at hmem
  | cons range ranges ih =>
      rcases range with ⟨b', lo', hi'⟩
      simp only [Mem.free_list] at hfree
      cases hhead : Mem.free m b' lo' hi' with
      | none => simp [hhead] at hfree
      | some m₁ =>
          have htail : Mem.free_list m₁ ranges = some m' := by
            simpa [hhead] using hfree
          rcases List.mem_cons.mp hmem with heq | htailMem
          · cases heq
            exact Mem.free_range_perm m b lo hi m₁ hhead
          · have hrange := ih htail htailMem
            intro ofs hofs
            exact Mem.perm_free_3 m b' lo' hi' m₁ hhead b ofs
              .Cur .Freeable (hrange ofs hofs)

omit TRANSL in
/-- `Cminorgenproof.nextblock_storev`. -/
theorem nextblock_storev {chunk : MemoryChunk} {m : Mem} {addr value : Val}
    {m' : Mem} (hstore : Mem.storev chunk m addr value = some m') :
    m'.nextblock = m.nextblock := by
  cases addr with
  | Vundef => simp [Mem.storev] at hstore
  | Vint n => simp [Mem.storev] at hstore
  | Vlong n => simp [Mem.storev] at hstore
  | Vfloat n => simp [Mem.storev] at hstore
  | Vsingle n => simp [Mem.storev] at hstore
  | Vptr b ofs =>
      simp only [Mem.storev] at hstore
      split at hstore
      · exact Mem.nextblock_store chunk m b (POfs.unsigned ofs) value m'
          hstore
      · contradiction

/-! ## Correspondence between environments and memory states -/

omit TRANSL in
/-- `Cminorgenproof.match_temps`. -/
def match_temps (f : Meminj) (le : Csharpminor.temp_env) (te : Cminor.env) : Prop :=
  ∀ id v, PTree.get id le = some v →
    ∃ v', PTree.get id te = some v' ∧ Val.inject f v v'

omit TRANSL in
/-- `Cminorgenproof.match_temps_invariant`. -/
theorem match_temps_invariant {f f' : Meminj} {le : Csharpminor.temp_env}
    {te : Cminor.env} (hmatch : match_temps f le te)
    (hincr : inject_incr f f') : match_temps f' le te := by
  intro id v hget
  rcases hmatch id v hget with ⟨v', hget', hinj⟩
  exact ⟨v', hget', val_inject_incr f f' v v' hincr hinj⟩

omit TRANSL in
/-- `Cminorgenproof.match_temps_assign`. -/
theorem match_temps_assign {f : Meminj} {le : Csharpminor.temp_env}
    {te : Cminor.env} {id : Ident} {v tv : Val}
    (hmatch : match_temps f le te) (hinj : Val.inject f v tv) :
    match_temps f (PTree.set id v le) (PTree.set id tv te) := by
  intro id' value hget
  rw [PTree.gsspec] at hget ⊢
  by_cases hid : id' = id
  · subst id'
    simp at hget ⊢
    cases hget
    exact hinj
  · simp only [if_neg hid] at hget ⊢
    exact hmatch id' value hget

omit TRANSL in
/-- `Cminorgenproof.match_var`. -/
inductive match_var (f : Meminj) (sp : Block) :
    Option (Block × Int) → Option Int → Prop where
  | match_var_local (b : Block) (sz ofs : Int)
      (hinj : Val.inject f (.Vptr b POfs.zero) (.Vptr sp (POfs.repr ofs))) :
      match_var f sp (some (b, sz)) (some ofs)
  | match_var_global : match_var f sp none none

omit TRANSL in
private theorem match_var_invariant {f₁ f₂ : Meminj} {sp : Block}
    {source : Option (Block × Int)} {target : Option Int}
    (hincr : inject_incr f₁ f₂) (hvar : match_var f₁ sp source target) :
    match_var f₂ sp source target := by
  cases hvar with
  | match_var_local b sz ofs hval =>
      exact .match_var_local b sz ofs
        (val_inject_incr f₁ f₂ _ _ hincr hval)
  | match_var_global => exact .match_var_global

omit TRANSL in
/-- `Cminorgenproof.match_env`. -/
structure match_env (f : Meminj) (cenv : compilenv)
    (e : Csharpminor.env) (sp lo hi : Block) : Prop where
  me_vars : ∀ id, match_var f sp (PTree.get id e) (PTree.get id cenv)
  me_low_high : Pos.le lo hi
  me_bounded : ∀ id b sz, PTree.get id e = some (b, sz) →
    Pos.le lo b ∧ Pos.lt b hi
  me_inv : ∀ b delta, f b = some (sp, delta) →
    ∃ id sz, PTree.get id e = some (b, sz)
  me_incr : ∀ b tb delta, f b = some (tb, delta) →
    Pos.lt b lo → Pos.lt tb sp

omit TRANSL in
/-- `Cminorgenproof.match_env_invariant`. -/
theorem match_env_invariant {f₁ : Meminj} {cenv : compilenv}
    {e : Csharpminor.env} {sp lo hi : Block} {f₂ : Meminj}
    (hme : match_env f₁ cenv e sp lo hi)
    (hincr : inject_incr f₁ f₂)
    (hback : ∀ b delta, f₂ b = some (sp, delta) →
      f₁ b = some (sp, delta))
    (hbelow : ∀ b, Pos.lt b lo → f₂ b = f₁ b) :
    match_env f₂ cenv e sp lo hi := by
  refine ⟨?_, hme.me_low_high, hme.me_bounded, ?_, ?_⟩
  · intro id
    exact match_var_invariant hincr (hme.me_vars id)
  · intro b delta hmap
    exact hme.me_inv b delta (hback b delta hmap)
  · intro b tb delta hmap hlt
    exact hme.me_incr b tb delta ((hbelow b hlt) ▸ hmap) hlt

omit TRANSL in
/-- `Cminorgenproof.inject_incr_separated_same`. -/
theorem inject_incr_separated_same {f₁ f₂ : Meminj} {m₁ m₁' : Mem}
    (hincr : inject_incr f₁ f₂)
    (hsep : inject_separated f₁ f₂ m₁ m₁')
    {b : Block} (hvalid : Mem.valid_block m₁ b) : f₂ b = f₁ b := by
  cases h₁ : f₁ b with
  | some pair =>
      rcases pair with ⟨b', delta⟩
      exact hincr b b' delta h₁
  | none =>
      cases h₂ : f₂ b with
      | none => rfl
      | some pair =>
          rcases pair with ⟨b', delta⟩
          exact False.elim ((hsep b b' delta h₁ h₂).1 hvalid)

omit TRANSL in
/-- `Cminorgenproof.inject_incr_separated_same'`. -/
theorem inject_incr_separated_same' {f₁ f₂ : Meminj} {m₁ m₁' : Mem}
    (hincr : inject_incr f₁ f₂)
    (hsep : inject_separated f₁ f₂ m₁ m₁')
    {b b' : Block} {delta : Int} (hmap : f₂ b = some (b', delta))
    (hvalid : Mem.valid_block m₁' b') : f₁ b = some (b', delta) := by
  cases h₁ : f₁ b with
  | none => exact False.elim ((hsep b b' delta h₁ hmap).2 hvalid)
  | some pair =>
      rcases pair with ⟨tb, d⟩
      have hmap' := hincr b tb d h₁
      rw [hmap] at hmap'
      cases hmap'
      rfl

omit TRANSL in
/-- `Cminorgenproof.match_env_external_call`. -/
theorem match_env_external_call {f₁ : Meminj} {cenv : compilenv}
    {e : Csharpminor.env} {sp lo hi : Block} {f₂ : Meminj}
    {m₁ m₁' : Mem} (hme : match_env f₁ cenv e sp lo hi)
    (hincr : inject_incr f₁ f₂)
    (hsep : inject_separated f₁ f₂ m₁ m₁')
    (hhi : Pos.le hi m₁.nextblock) (hsp : Pos.lt sp m₁'.nextblock) :
    match_env f₂ cenv e sp lo hi := by
  apply match_env_invariant hme hincr
  · intro b delta hmap
    exact inject_incr_separated_same' hincr hsep hmap hsp
  · intro b hlt
    apply inject_incr_separated_same hincr hsep
    exact Pos.lt_le_trans hlt (Pos.le_trans hme.me_low_high hhi)

omit TRANSL in
/-- `Cminorgenproof.match_env_alloc`. -/
theorem match_env_alloc {f₁ : Meminj} {id : Ident} {cenv : compilenv}
    {e : Csharpminor.env} {sp lo : Block} {m₁ : Mem} {sz : Int}
    {m₂ : Mem} {b : Block} {ofs : Int} {f₂ : Meminj}
    (hme : match_env f₁ (PTree.remove id cenv) e sp lo m₁.nextblock)
    (halloc : Mem.alloc m₁ 0 sz = (m₂, b))
    (hcenv : PTree.get id cenv = some ofs)
    (hincr : inject_incr f₁ f₂)
    (hnew : f₂ b = some (sp, ofs))
    (hother : ∀ b', b' ≠ b → f₂ b' = f₁ b')
    (henv : PTree.get id e = none) :
    match_env f₂ cenv (PTree.set id (b, sz) e) sp lo m₂.nextblock := by
  have hnext : m₂.nextblock = m₁.nextblock.succ :=
    Mem.nextblock_alloc m₁ 0 sz m₂ b halloc
  have hresult : b = m₁.nextblock :=
    Mem.alloc_result m₁ 0 sz m₂ b halloc
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro id'
    rw [PTree.gsspec]
    by_cases hid : id' = id
    · subst id'
      simp only [hcenv]
      apply match_var.match_var_local b sz ofs
      exact .inject_ptr b POfs.zero sp (POfs.repr ofs) ofs hnew (by
        simp [POfs.add, POfs.zero, I64.add_zero_l])
    · simp only [if_neg hid]
      have hvar := match_var_invariant hincr (hme.me_vars id')
      rw [PTree.gro id' id cenv hid] at hvar
      exact hvar
  · rw [hnext]
    exact Pos.le_trans hme.me_low_high (Pos.le_succ _)
  · intro id' block size hget
    rw [PTree.gsspec] at hget
    by_cases hid : id' = id
    · subst id'
      simp at hget
      rcases hget with ⟨hb, hsize⟩
      subst block
      subst size
      refine ⟨?_, ?_⟩
      · simpa [hresult] using hme.me_low_high
      · exact Mem.valid_new_block m₁ 0 sz m₂ b halloc
    · simp only [if_neg hid] at hget
      rcases hme.me_bounded id' block size hget with ⟨hlo, hhi⟩
      exact ⟨hlo, Mem.valid_block_alloc m₁ 0 sz m₂ b halloc block hhi⟩
  · intro block delta hmap
    by_cases hb : block = b
    · subst block
      rw [hnew] at hmap
      cases hmap
      exact ⟨id, sz, PTree.gss id (b, sz) e⟩
    · have hold : f₁ block = some (sp, delta) := by
        rw [← hother block hb]
        exact hmap
      rcases hme.me_inv block delta hold with ⟨id', size, hget⟩
      have hid : id' ≠ id := by
        intro heq
        subst id'
        rw [henv] at hget
        contradiction
      exact ⟨id', size, by rw [PTree.gso id' id (b, sz) e hid]; exact hget⟩
  · intro block target delta hmap hlt
    have hb : block ≠ b := by
      intro heq
      subst block
      rw [hresult] at hlt
      exact (Pos.lt_irrefl _) (Pos.lt_le_trans hlt hme.me_low_high)
    exact hme.me_incr block target delta ((hother block hb) ▸ hmap) hlt

omit TRANSL in
/-- `Cminorgenproof.match_bounds`. -/
def match_bounds (e : Csharpminor.env) (m : Mem) : Prop :=
  ∀ id b sz ofs p, PTree.get id e = some (b, sz) →
    Mem.perm m b ofs .Max p → 0 ≤ ofs ∧ ofs < sz

omit TRANSL in
/-- `Cminorgenproof.match_bounds_invariant`. -/
theorem match_bounds_invariant {e : Csharpminor.env} {m₁ m₂ : Mem}
    (hmatch : match_bounds e m₁)
    (hperm : ∀ id b sz ofs p, PTree.get id e = some (b, sz) →
      Mem.perm m₂ b ofs .Max p → Mem.perm m₁ b ofs .Max p) :
    match_bounds e m₂ := by
  intro id b sz ofs p hget hp
  exact hmatch id b sz ofs p hget (hperm id b sz ofs p hget hp)

omit TRANSL in
/-- `Cminorgenproof.is_reachable_from_env`. -/
inductive is_reachable_from_env (f : Meminj) (e : Csharpminor.env)
    (sp : Block) (ofs : Int) : Prop where
  | intro (id : Ident) (b : Block) (sz delta : Int)
      (hget : PTree.get id e = some (b, sz))
      (hmap : f b = some (sp, delta))
      (hrange : delta ≤ ofs ∧ ofs < delta + sz) :
      is_reachable_from_env f e sp ofs

omit TRANSL in
/-- `Cminorgenproof.padding_freeable`. -/
def padding_freeable (f : Meminj) (e : Csharpminor.env) (tm : Mem)
    (sp : Block) (sz : Int) : Prop :=
  ∀ ofs, 0 ≤ ofs ∧ ofs < sz →
    Mem.perm tm sp ofs .Cur .Freeable ∨ is_reachable_from_env f e sp ofs

omit TRANSL in
/-- `Cminorgenproof.padding_freeable_invariant`. -/
theorem padding_freeable_invariant {f₁ : Meminj} {e : Csharpminor.env}
    {tm₁ : Mem} {sp : Block} {sz : Int} {cenv : compilenv}
    {lo hi : Block} {f₂ : Meminj} {tm₂ : Mem}
    (hfree : padding_freeable f₁ e tm₁ sp sz)
    (hme : match_env f₁ cenv e sp lo hi)
    (hperm : ∀ ofs, Mem.perm tm₁ sp ofs .Cur .Freeable →
      Mem.perm tm₂ sp ofs .Cur .Freeable)
    (hsame : ∀ b, Pos.lt b hi → f₂ b = f₁ b) :
    padding_freeable f₂ e tm₂ sp sz := by
  intro ofs hrange
  rcases hfree ofs hrange with hp | hreach
  · exact Or.inl (hperm ofs hp)
  · right
    cases hreach with
    | intro id b size delta hget hmap hofs =>
        have hb := (hme.me_bounded id b size hget).2
        exact .intro id b size delta hget ((hsame b hb) ▸ hmap) hofs

omit TRANSL in
private def reachableBinding (f : Meminj) (sp : Block) (ofs : Int) :
    Ident × (Block × Int) → Bool
  | (_, (b, sz)) =>
      match f b with
      | none => false
      | some (sp', delta) =>
          (decide (sp' = sp) && decide (delta ≤ ofs)) &&
            decide (ofs < delta + sz)

omit TRANSL in
/-- `Cminorgenproof.is_reachable_from_env_dec`. -/
theorem is_reachable_from_env_dec (f : Meminj) (e : Csharpminor.env)
    (sp : Block) (ofs : Int) :
    is_reachable_from_env f e sp ofs ∨
      ¬is_reachable_from_env f e sp ofs := by
  cases hany : (PTree.elements e).any (reachableBinding f sp ofs) with
  | true =>
      left
      rw [List.any_eq_true] at hany
      rcases hany with ⟨⟨id, b, sz⟩, hmem, hp⟩
      cases hmap : f b with
      | none => simp [reachableBinding, hmap] at hp
      | some pair =>
          rcases pair with ⟨sp', delta⟩
          simp only [reachableBinding, hmap, Bool.and_eq_true,
            decide_eq_true_eq] at hp
          rcases hp with ⟨⟨hsp, hlo⟩, hhi⟩
          subst sp'
          exact .intro id b sz delta (PTree.elements_complete e id (b, sz) hmem)
            hmap ⟨hlo, hhi⟩
  | false =>
      right
      intro hreach
      cases hreach with
      | intro id b sz delta hget hmap hrange =>
          have hmem : (id, (b, sz)) ∈ PTree.elements e :=
            PTree.elements_correct e id (b, sz) hget
          have hp : reachableBinding f sp ofs (id, (b, sz)) = true := by
            simp [reachableBinding, hmap, hrange.1, hrange.2]
          have htrue : (PTree.elements e).any (reachableBinding f sp ofs) = true := by
            rw [List.any_eq_true]
            exact ⟨(id, (b, sz)), hmem, hp⟩
          rw [hany] at htrue
          contradiction

/-- `Cminorgenproof.match_globalenvs`. -/
inductive match_globalenvs (f : Meminj) (bound : Block) : Prop where
  | intro
      (domain : ∀ b, Pos.lt b bound → f b = some (b, 0))
      (image : ∀ b₁ b₂ delta, f b₁ = some (b₂, delta) →
        Pos.lt b₂ bound → b₁ = b₂)
      (symbols : ∀ id b, Genv.find_symbol (ge prog) id = some b →
        Pos.lt b bound)
      (functions : ∀ b fd, Genv.find_funct_ptr (ge prog) b = some fd →
        Pos.lt b bound)
      (varinfos : ∀ b gv, Genv.find_var_info (ge prog) b = some gv →
        Pos.lt b bound) :
      match_globalenvs f bound

omit TRANSL in
/-- `Cminorgenproof.inj_preserves_globals`. -/
theorem inj_preserves_globals {f : Meminj} {hi : Block}
    (hmatch : match_globalenvs prog f hi) :
    meminj_preserves_globals (ge prog) f := by
  cases hmatch with
  | intro hdomain himage hsymbols _ hvarinfos =>
      constructor
      · intro id b hfind
        exact hdomain b (hsymbols id b hfind)
      constructor
      · intro b gv hfind
        exact hdomain b (hvarinfos b gv hfind)
      · intro b₁ b₂ delta gv hfind hmap
        exact (himage b₁ b₂ delta hmap (hvarinfos b₂ gv hfind)).symm

omit TRANSL in
/-- `Cminorgenproof.frame`. -/
inductive frame : Type where
  | Frame (cenv : compilenv) (tf : Cminor.Function)
      (e : Csharpminor.env) (le : Csharpminor.temp_env) (te : Cminor.env)
      (sp lo hi : Block)

omit TRANSL in
/-- `Cminorgenproof.callstack`. -/
abbrev callstack := List frame

/-- `Cminorgenproof.match_callstack`. -/
inductive match_callstack (f : Meminj) (m tm : Mem) :
    callstack → Block → Block → Prop where
  | nil (hi bound tbound : Block)
      (hglobal : match_globalenvs prog f hi)
      (hbound : Pos.le hi bound) (htbound : Pos.le hi tbound) :
      match_callstack f m tm [] bound tbound
  | cons (cenv : compilenv) (tf : Cminor.Function)
      (e : Csharpminor.env) (le : Csharpminor.temp_env) (te : Cminor.env)
      (sp lo hi : Block) (cs : callstack) (bound tbound : Block)
      (hbound : Pos.le hi bound) (htbound : Pos.lt sp tbound)
      (htemps : match_temps f le te)
      (henv : match_env f cenv e sp lo hi)
      (hbounds : match_bounds e m)
      (hperm : padding_freeable f e tm sp tf.fn_stackspace)
      (hstack : match_callstack f m tm cs lo sp) :
      match_callstack f m tm (.Frame cenv tf e le te sp lo hi :: cs)
        bound tbound

omit TRANSL in
/-- `Cminorgenproof.match_callstack_match_globalenvs`. -/
theorem match_callstack_match_globalenvs {f : Meminj} {m tm : Mem}
    {cs : callstack} {bound tbound : Block}
    (hmatch : match_callstack prog f m tm cs bound tbound) :
    ∃ hi, match_globalenvs prog f hi := by
  induction hmatch with
  | nil hi _ _ hglobal _ _ => exact ⟨hi, hglobal⟩
  | cons => assumption

omit TRANSL in
/-- `Cminorgenproof.match_callstack_invariant`. -/
theorem match_callstack_invariant {f₁ : Meminj} {m₁ tm₁ : Mem}
    {f₂ : Meminj} {m₂ tm₂ : Mem} {cs : callstack}
    {bound tbound : Block}
    (hmatch : match_callstack prog f₁ m₁ tm₁ cs bound tbound)
    (hincr : inject_incr f₁ f₂)
    (hperm : ∀ b ofs p, Pos.lt b bound → Mem.perm m₂ b ofs .Max p →
      Mem.perm m₁ b ofs .Max p)
    (htperm : ∀ sp ofs, Pos.lt sp tbound →
      Mem.perm tm₁ sp ofs .Cur .Freeable →
      Mem.perm tm₂ sp ofs .Cur .Freeable)
    (hsame : ∀ b, Pos.lt b bound → f₂ b = f₁ b)
    (hback : ∀ b b' delta, f₂ b = some (b', delta) →
      Pos.lt b' tbound → f₁ b = some (b', delta)) :
    match_callstack prog f₂ m₂ tm₂ cs bound tbound := by
  induction hmatch generalizing f₂ m₂ tm₂ with
  | nil hi bound tbound hglobal hbound htbound =>
      apply match_callstack.nil hi bound tbound
      · cases hglobal with
        | intro hdomain himage hsymbols hfunctions hvarinfos =>
            exact .intro
              (fun b hb => (hsame b (Pos.lt_le_trans hb hbound)) ▸ hdomain b hb)
              (fun b₁ b₂ delta hmap hb₂ => himage b₁ b₂ delta
                (hback b₁ b₂ delta hmap
                  (Pos.lt_le_trans hb₂ htbound)) hb₂)
              hsymbols hfunctions hvarinfos
      · exact hbound
      · exact htbound
  | cons cenv tf e le te sp lo hi cs bound tbound hbound htbound htemps
      henv hbounds hpadding hstack ih =>
      have hlohi : Pos.le lo hi := henv.me_low_high
      apply match_callstack.cons cenv tf e le te sp lo hi cs bound tbound
      · exact hbound
      · exact htbound
      · exact match_temps_invariant htemps hincr
      · apply match_env_invariant henv hincr
        · intro b delta hmap
          exact hback b sp delta hmap htbound
        · intro b hb
          exact hsame b (Pos.lt_le_trans hb (Pos.le_trans hlohi hbound))
      · apply match_bounds_invariant hbounds
        intro id b sz ofs p hget hp
        exact hperm b ofs p
          (Pos.lt_le_trans (henv.me_bounded id b sz hget).2 hbound) hp
      · apply padding_freeable_invariant hpadding henv
        · intro ofs hp
          exact htperm sp ofs htbound hp
        · intro b hb
          exact hsame b (Pos.lt_le_trans hb hbound)
      · apply ih hincr
        · intro b ofs p hb hp
          exact hperm b ofs p
            (Pos.lt_le_trans hb (Pos.le_trans hlohi hbound)) hp
        · intro target ofs htarget hp
          exact htperm target ofs (Pos.lt_trans htarget htbound) hp
        · intro b hb
          exact hsame b (Pos.lt_le_trans hb (Pos.le_trans hlohi hbound))
        · intro b target delta hmap htarget
          exact hback b target delta hmap (Pos.lt_trans htarget htbound)

omit TRANSL in
/-- `Cminorgenproof.match_callstack_incr_bound`. -/
theorem match_callstack_incr_bound {f : Meminj} {m tm : Mem}
    {cs : callstack} {bound tbound bound' tbound' : Block}
    (hmatch : match_callstack prog f m tm cs bound tbound)
    (hbound : Pos.le bound bound') (htbound : Pos.le tbound tbound') :
    match_callstack prog f m tm cs bound' tbound' := by
  cases hmatch with
  | nil hi _ _ hglobal hlo htlo =>
      exact .nil hi bound' tbound' hglobal
        (Pos.le_trans hlo hbound) (Pos.le_trans htlo htbound)
  | cons cenv tf e le te sp lo hi cs _ _ hlo htlo htemps henv hbounds
      hpadding hstack =>
      exact .cons cenv tf e le te sp lo hi cs bound' tbound'
        (Pos.le_trans hlo hbound) (Pos.lt_le_trans htlo htbound)
        htemps henv hbounds hpadding hstack

omit TRANSL in
/-- `Cminorgenproof.match_callstack_set_temp`. -/
theorem match_callstack_set_temp {f : Meminj} {cenv : compilenv}
    {e : Csharpminor.env} {le : Csharpminor.temp_env} {te : Cminor.env}
    {sp lo hi : Block} {cs : callstack} {bound tbound : Block}
    {m tm : Mem} {tf : Cminor.Function} {id : Ident} {v tv : Val}
    (hinj : Val.inject f v tv)
    (hmatch : match_callstack prog f m tm
      (.Frame cenv tf e le te sp lo hi :: cs) bound tbound) :
    match_callstack prog f m tm
      (.Frame cenv tf e (PTree.set id v le) (PTree.set id tv te) sp lo hi :: cs)
      bound tbound := by
  have hbound : Pos.le hi bound := by cases hmatch <;> assumption
  have htbound : Pos.lt sp tbound := by cases hmatch <;> assumption
  have htemps : match_temps f le te := by cases hmatch <;> assumption
  have henv : match_env f cenv e sp lo hi := by cases hmatch <;> assumption
  have hbounds : match_bounds e m := by cases hmatch <;> assumption
  have hpadding : padding_freeable f e tm sp tf.fn_stackspace := by
    cases hmatch <;> assumption
  have hstack : match_callstack prog f m tm cs lo sp := by
    cases hmatch <;> assumption
  exact .cons cenv tf e (PTree.set id v le) (PTree.set id tv te)
    sp lo hi cs bound tbound hbound htbound
    (match_temps_assign htemps hinj) henv hbounds hpadding hstack

omit TRANSL in
/-- `Cminorgenproof.in_blocks_of_env`. -/
theorem in_blocks_of_env {e : Csharpminor.env} {id : Ident}
    {b : Block} {sz : Int} (hget : PTree.get id e = some (b, sz)) :
    (b, 0, sz) ∈ Csharpminor.blocks_of_env e := by
  unfold Csharpminor.blocks_of_env
  apply List.mem_map.mpr
  exact ⟨(id, (b, sz)), PTree.elements_correct e id (b, sz) hget, rfl⟩

omit TRANSL in
/-- `Cminorgenproof.in_blocks_of_env_inv`. -/
theorem in_blocks_of_env_inv {b : Block} {lo hi : Int}
    {e : Csharpminor.env}
    (hmem : (b, lo, hi) ∈ Csharpminor.blocks_of_env e) :
    ∃ id, PTree.get id e = some (b, hi) ∧ lo = 0 := by
  unfold Csharpminor.blocks_of_env at hmem
  rw [List.mem_map] at hmem
  rcases hmem with ⟨⟨id, b', sz⟩, hentry, heq⟩
  simp [Csharpminor.block_of_binding] at heq
  rcases heq with ⟨hb, hlo, hhi⟩
  subst b'
  subst lo
  subst sz
  exact ⟨id, PTree.elements_complete e id (b, hi) hentry, rfl⟩

omit TRANSL in
/-- `Cminorgenproof.match_callstack_freelist`. -/
theorem match_callstack_freelist {f : Meminj} {cenv : compilenv}
    {tf : Cminor.Function} {e : Csharpminor.env}
    {le : Csharpminor.temp_env} {te : Cminor.env} {sp lo hi : Block}
    {cs : callstack} {m m' tm : Mem}
    (hinj : Mem.inject f m tm)
    (hfreelist : Mem.free_list m (Csharpminor.blocks_of_env e) = some m')
    (hmatch : match_callstack prog f m tm
      (.Frame cenv tf e le te sp lo hi :: cs) m.nextblock tm.nextblock) :
    ∃ tm', Mem.free tm sp 0 tf.fn_stackspace = some tm' ∧
      match_callstack prog f m' tm' cs m'.nextblock tm'.nextblock ∧
      Mem.inject f m' tm' := by
  have henv : match_env f cenv e sp lo hi := by
    cases hmatch <;> assumption
  have hbounds : match_bounds e m := by
    cases hmatch <;> assumption
  have hpadding : padding_freeable f e tm sp tf.fn_stackspace := by
    cases hmatch <;> assumption
  have hstack : match_callstack prog f m tm cs lo sp := by
    cases hmatch <;> assumption
  have htopBound : Pos.le hi m.nextblock := by
    cases hmatch <;> assumption
  have hspBound : Pos.lt sp tm.nextblock := by
    cases hmatch <;> assumption
  have htargetRange : Mem.range_perm tm sp 0 tf.fn_stackspace
      .Cur .Freeable := by
    intro ofs hofs
    rcases hpadding ofs hofs with hp | hreach
    · exact hp
    · cases hreach with
      | intro id b sz delta hget hmap hrange =>
          have hsourceRange : Mem.range_perm m b 0 sz .Cur .Freeable :=
            free_list_freeable hfreelist (in_blocks_of_env hget)
          have hsource : Mem.perm m b (ofs - delta) .Cur .Freeable :=
            hsourceRange (ofs - delta) (by omega)
          have htarget := Mem.perm_inject hmap hinj hsource
          have heq : ofs - delta + delta = ofs := by omega
          rw [heq] at htarget
          exact htarget
  obtain ⟨tm', hfree⟩ :=
    Mem.range_perm_free tm sp 0 tf.fn_stackspace htargetRange
  have hmnext : m'.nextblock = m.nextblock := nextblock_freelist hfreelist
  have htmnext : tm'.nextblock = tm.nextblock :=
    Mem.nextblock_free tm sp 0 tf.fn_stackspace tm' hfree
  have hstack' : match_callstack prog f m' tm' cs lo sp := by
    apply match_callstack_invariant prog hstack (inject_incr_refl f)
    · intro b ofs p _ hp
      exact (Mem.perm_free_list hfreelist hp).1
    · intro b ofs hb hp
      exact Mem.perm_free_1 tm sp 0 tf.fn_stackspace tm' hfree
        b ofs .Cur .Freeable (Or.inl (by
          intro heq
          subst b
          exact (Pos.lt_irrefl _) hb)) hp
    · intro _ _
      rfl
    · intro _ _ _ hmap _
      exact hmap
  have hstack'' : match_callstack prog f m' tm' cs
      m'.nextblock tm'.nextblock := by
    apply match_callstack_incr_bound prog hstack'
    · rw [hmnext]
      exact Pos.le_trans henv.me_low_high htopBound
    · rw [htmnext]
      exact Pos.lt_le hspBound
  have hinj' : Mem.inject f m' tm' := by
    apply Mem.free_inject hinj hfreelist hfree
    intro b delta ofs k p hmap hp _ _
    rcases henv.me_inv b delta hmap with ⟨id, sz, hget⟩
    have hrange := hbounds id b sz ofs p hget
      (Mem.perm_max m b ofs k p hp)
    exact ⟨0, sz, in_blocks_of_env hget, hrange.1, hrange.2⟩
  exact ⟨tm', hfree, hstack'', hinj'⟩

omit TRANSL in
/-- `Cminorgenproof.match_callstack_external_call`. -/
theorem match_callstack_external_call {f₁ f₂ : Meminj}
    {m₁ m₂ m₁' m₂' : Mem}
    (_hunmapped : Mem.unchanged_on (loc_unmapped f₁) m₁ m₂)
    (houtOfReach : Mem.unchanged_on (loc_out_of_reach f₁ m₁) m₁' m₂')
    (hincr : inject_incr f₁ f₂)
    (hseparated : inject_separated f₁ f₂ m₁ m₁')
    (hmaxPerms : ∀ b ofs p, Mem.valid_block m₁ b →
      Mem.perm m₂ b ofs .Max p → Mem.perm m₁ b ofs .Max p)
    {cs : callstack} {bound tbound : Block}
    (hmatch : match_callstack prog f₁ m₁ m₁' cs bound tbound)
    (hbound : Pos.le bound m₁.nextblock)
    (htbound : Pos.le tbound m₁'.nextblock) :
    match_callstack prog f₂ m₂ m₂' cs bound tbound := by
  induction hmatch with
  | nil hi bound tbound hglobal hibound hitbound =>
      cases hglobal with
      | intro hdomain himage hsymbols hfunctions hvarinfos =>
          apply match_callstack.nil hi bound tbound
          · apply match_globalenvs.intro
            · intro b hb
              exact hincr b b 0 (hdomain b hb)
            · intro b₁ b₂ delta hmap hb₂
              have hvalid : Mem.valid_block m₁' b₂ :=
                Pos.lt_le_trans hb₂ (Pos.le_trans hitbound htbound)
              have hold := inject_incr_separated_same' hincr hseparated hmap hvalid
              exact himage b₁ b₂ delta hold hb₂
            · exact hsymbols
            · exact hfunctions
            · exact hvarinfos
          · exact hibound
          · exact hitbound
  | cons cenv tf e le te sp lo hi cs bound tbound hibound hspbound
      htemps henv hbounds hpadding hstack ih =>
      apply match_callstack.cons cenv tf e le te sp lo hi cs bound tbound
      · exact hibound
      · exact hspbound
      · exact match_temps_invariant htemps hincr
      · apply match_env_external_call henv hincr hseparated
        · exact Pos.le_trans hibound hbound
        · exact Pos.lt_le_trans hspbound htbound
      · apply match_bounds_invariant hbounds
        intro id b sz ofs p hget hp
        apply hmaxPerms b ofs p
        · exact Pos.lt_le_trans (henv.me_bounded id b sz hget).2
            (Pos.le_trans hibound hbound)
        · exact hp
      · intro ofs hrange
        rcases is_reachable_from_env_dec f₁ e sp ofs with hreach | hnreach
        · cases hreach with
          | intro id b sz delta hget hmap hofs =>
              exact Or.inr (.intro id b sz delta hget
                (hincr b sp delta hmap) hofs)
        · rcases hpadding ofs hrange with hp | hreach
          · apply Or.inl
            apply Mem.perm_unchanged_on houtOfReach
            · unfold loc_out_of_reach
              intro b delta hmap hperm
              rcases henv.me_inv b delta hmap with ⟨id, sz, hget⟩
              have hofs := hbounds id b sz (ofs - delta) .Nonempty
                hget hperm
              apply hnreach
              exact .intro id b sz delta hget hmap ⟨by omega, by omega⟩
            · exact hp
          · exact False.elim (hnreach hreach)
      · apply ih
        · exact Pos.le_trans henv.me_low_high (Pos.le_trans hibound hbound)
        · exact Pos.lt_le (Pos.lt_le_trans hspbound htbound)

omit TRANSL in
/-- `Cminorgenproof.match_callstack_alloc_right`. -/
theorem match_callstack_alloc_right {f : Meminj} {m tm : Mem}
    {cs : callstack} {tf : Cminor.Function} {tm' : Mem} {sp : Block}
    {le : Csharpminor.temp_env} {te : Cminor.env} {cenv : compilenv}
    (hstack : match_callstack prog f m tm cs m.nextblock tm.nextblock)
    (halloc : Mem.alloc tm 0 tf.fn_stackspace = (tm', sp))
    (hinj : Mem.inject f m tm) (htemps : match_temps f le te)
    (hcenv : ∀ id, PTree.get id cenv = none) :
    match_callstack prog f m tm'
      (.Frame cenv tf Csharpminor.empty_env le te sp m.nextblock m.nextblock :: cs)
      m.nextblock tm'.nextblock := by
  have hnext : tm'.nextblock = tm.nextblock.succ :=
    Mem.nextblock_alloc tm 0 tf.fn_stackspace tm' sp halloc
  have hresult : sp = tm.nextblock :=
    Mem.alloc_result tm 0 tf.fn_stackspace tm' sp halloc
  have hinner : match_callstack prog f m tm' cs m.nextblock tm.nextblock := by
    apply match_callstack_invariant prog hstack (inject_incr_refl f)
    · intro _ _ _ _ hp
      exact hp
    · intro b ofs _ hp
      exact Mem.perm_alloc_1 tm 0 tf.fn_stackspace tm' sp halloc
        b ofs .Cur .Freeable hp
    · intro _ _
      rfl
    · intro _ _ _ hmap _
      exact hmap
  apply match_callstack.cons cenv tf Csharpminor.empty_env le te sp
    m.nextblock m.nextblock cs m.nextblock tm'.nextblock
  · exact Pos.le_refl _
  · exact Mem.valid_new_block tm 0 tf.fn_stackspace tm' sp halloc
  · exact htemps
  · refine ⟨?_, Pos.le_refl _, ?_, ?_, ?_⟩
    · intro id
      rw [hcenv id]
      change match_var f sp none none
      exact .match_var_global
    · intro id b sz hget
      change none = some (b, sz) at hget
      contradiction
    · intro b delta hmap
      exact False.elim (Mem.fresh_block_alloc tm 0 tf.fn_stackspace tm' sp
        halloc (Mem.valid_block_inject_2 hmap hinj))
    · intro b target delta hmap hb
      have hvalid := Mem.valid_block_inject_2 hmap hinj
      rw [hresult]
      exact hvalid
  · intro id b sz ofs p hget _
    change none = some (b, sz) at hget
    contradiction
  · intro ofs hofs
    exact Or.inl (Mem.perm_alloc_2 tm 0 tf.fn_stackspace tm' sp halloc
      ofs .Cur hofs)
  · rw [hresult]
    exact hinner

omit TRANSL in
/-- `Cminorgenproof.match_callstack_alloc_left`. -/
theorem match_callstack_alloc_left {f₁ : Meminj} {m₁ tm : Mem}
    {id : Ident} {cenv : compilenv} {tf : Cminor.Function}
    {e : Csharpminor.env} {le : Csharpminor.temp_env} {te : Cminor.env}
    {sp lo : Block} {cs : callstack} {sz : Int} {m₂ : Mem} {b : Block}
    {f₂ : Meminj} {ofs : Int}
    (hmatch : match_callstack prog f₁ m₁ tm
      (.Frame (PTree.remove id cenv) tf e le te sp lo m₁.nextblock :: cs)
      m₁.nextblock tm.nextblock)
    (halloc : Mem.alloc m₁ 0 sz = (m₂, b))
    (hcenv : PTree.get id cenv = some ofs)
    (hincr : inject_incr f₁ f₂)
    (hnew : f₂ b = some (sp, ofs))
    (hother : ∀ b', b' ≠ b → f₂ b' = f₁ b')
    (henvId : PTree.get id e = none) :
    match_callstack prog f₂ m₂ tm
      (.Frame cenv tf (PTree.set id (b, sz) e) le te sp lo m₂.nextblock :: cs)
      m₂.nextblock tm.nextblock := by
  have henv : match_env f₁ (PTree.remove id cenv) e sp lo m₁.nextblock := by
    cases hmatch <;> assumption
  have htemps : match_temps f₁ le te := by
    cases hmatch <;> assumption
  have hbounds : match_bounds e m₁ := by
    cases hmatch <;> assumption
  have hpadding : padding_freeable f₁ e tm sp tf.fn_stackspace := by
    cases hmatch <;> assumption
  have hstack : match_callstack prog f₁ m₁ tm cs lo sp := by
    cases hmatch <;> assumption
  have htbound : Pos.lt sp tm.nextblock := by
    cases hmatch <;> assumption
  have hresult : b = m₁.nextblock :=
    Mem.alloc_result m₁ 0 sz m₂ b halloc
  have hlo : Pos.le lo m₁.nextblock := henv.me_low_high
  have hstack' : match_callstack prog f₂ m₂ tm cs lo sp := by
    apply match_callstack_invariant prog hstack hincr
    · intro block off p hlt hp
      apply Mem.perm_alloc_4 m₁ 0 sz m₂ b halloc
        block off .Max p hp
      intro heq
      subst block
      rw [hresult] at hlt
      exact (Pos.lt_irrefl _) (Pos.lt_le_trans hlt hlo)
    · intro _ _ _ hp
      exact hp
    · intro block hlt
      apply hother block
      intro heq
      subst block
      rw [hresult] at hlt
      exact (Pos.lt_irrefl _) (Pos.lt_le_trans hlt hlo)
    · intro block target delta hmap htarget
      have hb : block ≠ b := by
        intro heq
        subst block
        rw [hnew] at hmap
        have hp : (sp, ofs) = (target, delta) := Option.some.inj hmap
        have htargetEq : sp = target := congrArg Prod.fst hp
        subst target
        exact (Pos.lt_irrefl _) htarget
      rw [← hother block hb]
      exact hmap
  apply match_callstack.cons cenv tf (PTree.set id (b, sz) e) le te sp lo
    m₂.nextblock cs m₂.nextblock tm.nextblock
  · exact Pos.le_refl _
  · exact htbound
  · exact match_temps_invariant htemps hincr
  · exact match_env_alloc henv halloc hcenv hincr hnew hother henvId
  · intro id' block size off p hget hp
    rw [PTree.gsspec] at hget
    by_cases hid : id' = id
    · subst id'
      simp at hget
      rcases hget with ⟨hb, hsize⟩
      subst block
      subst size
      exact Mem.perm_alloc_3 m₁ 0 sz m₂ b halloc off .Max p hp
    · simp only [if_neg hid] at hget
      have hblockBound := (henv.me_bounded id' block size hget).2
      have hb : block ≠ b := by
        intro heq
        subst block
        rw [hresult] at hblockBound
        exact (Pos.lt_irrefl _) hblockBound
      exact hbounds id' block size off p hget
        (Mem.perm_alloc_4 m₁ 0 sz m₂ b halloc block off .Max p hp hb)
  · intro off hrange
    rcases hpadding off hrange with hp | hreach
    · exact Or.inl hp
    · right
      cases hreach with
      | intro id' block size delta hget hmap hoff =>
          have hid : id' ≠ id := by
            intro heq
            subst id'
            rw [henvId] at hget
            contradiction
          exact .intro id' block size delta
            (by rw [PTree.gso id' id (b, sz) e hid]; exact hget)
            (hincr block sp delta hmap) hoff
  · exact hstack'

omit TRANSL in
/-- `Cminorgenproof.cenv_remove`. -/
def cenv_remove (cenv : compilenv) (vars : List (Ident × Int)) : compilenv :=
  vars.foldr (fun idSize ce => PTree.remove idSize.1 ce) cenv

omit TRANSL in
/-- `Cminorgenproof.cenv_remove_gso`. -/
theorem cenv_remove_gso {id : Ident} {vars : List (Ident × Int)}
    {cenv : compilenv} (hnot : id ∉ vars.map Prod.fst) :
    PTree.get id (cenv_remove cenv vars) = PTree.get id cenv := by
  induction vars with
  | nil => rfl
  | cons entry vars ih =>
      rcases entry with ⟨id', size⟩
      simp only [cenv_remove, List.foldr]
      rw [PTree.gro]
      · apply ih
        intro hmem
        apply hnot
        exact List.mem_cons_of_mem id' hmem
      · intro heq
        apply hnot
        simp [heq]

omit TRANSL in
/-- `Cminorgenproof.cenv_remove_gss`. -/
theorem cenv_remove_gss {id : Ident} {vars : List (Ident × Int)}
    {cenv : compilenv} (hmem : id ∈ vars.map Prod.fst) :
    PTree.get id (cenv_remove cenv vars) = none := by
  induction vars with
  | nil => simp at hmem
  | cons entry vars ih =>
      rcases entry with ⟨id', size⟩
      simp only [cenv_remove, List.foldr]
      rw [PTree.grspec]
      by_cases heq : id = id'
      · simp [heq]
      · simp only [if_neg heq]
        apply ih
        simp only [List.map_cons, List.mem_cons] at hmem
        exact hmem.resolve_left heq

omit TRANSL in
/-- `Cminorgenproof.cenv_compat`. -/
def cenv_compat (cenv : compilenv) (vars : List (Ident × Int))
    (tsz : Int) : Prop :=
  ∀ id sz, (id, sz) ∈ vars → ∃ ofs,
    PTree.get id cenv = some ofs ∧ Mem.inj_offset_aligned ofs sz ∧
      0 ≤ ofs ∧ ofs + max 0 sz ≤ tsz

omit TRANSL in
/-- `Cminorgenproof.cenv_separated`. -/
def cenv_separated (cenv : compilenv) (vars : List (Ident × Int)) : Prop :=
  ∀ id₁ sz₁ ofs₁ id₂ sz₂ ofs₂,
    (id₁, sz₁) ∈ vars → (id₂, sz₂) ∈ vars →
    PTree.get id₁ cenv = some ofs₁ →
    PTree.get id₂ cenv = some ofs₂ → id₁ ≠ id₂ →
    ofs₁ + sz₁ ≤ ofs₂ ∨ ofs₂ + sz₂ ≤ ofs₁

omit TRANSL in
/-- `Cminorgenproof.cenv_mem_separated`. -/
def cenv_mem_separated (cenv : compilenv) (vars : List (Ident × Int))
    (f : Meminj) (sp : Block) (m : Mem) : Prop :=
  ∀ id sz ofs b delta ofs' k p, (id, sz) ∈ vars →
    PTree.get id cenv = some ofs → f b = some (sp, delta) →
    Mem.perm m b ofs' k p → ofs ≤ ofs' + delta →
    ofs' + delta < sz + ofs → False

omit TRANSL in
/-- `Cminorgenproof.match_callstack_alloc_variables_rec`. -/
theorem match_callstack_alloc_variables_rec {tm : Mem} {sp : Block}
    {tf : Cminor.Function} {cenv : compilenv}
    {le : Csharpminor.temp_env} {te : Cminor.env} {lo : Block}
    {cs : callstack}
    (hvalid : Mem.valid_block tm sp)
    (hrepresentable : tf.fn_stackspace ≤ POfs.max_unsigned)
    (hstackSize : ∀ ofs k p, Mem.perm tm sp ofs k p →
      0 ≤ ofs ∧ ofs < tf.fn_stackspace)
    (hstackPerms : ∀ ofs k p, 0 ≤ ofs → ofs < tf.fn_stackspace →
      Mem.perm tm sp ofs k p)
    {e₁ : Csharpminor.env} {m₁ : Mem} {vars : List (Ident × Int)}
    {e₂ : Csharpminor.env} {m₂ : Mem}
    (hallocVars : Csharpminor.AllocVariables e₁ m₁ vars e₂ m₂)
    {f₁ : Meminj}
    (hnorepet : ListNorepet (vars.map Prod.fst))
    (hcompat : cenv_compat cenv vars tf.fn_stackspace)
    (hseparated : cenv_separated cenv vars)
    (hmemSeparated : cenv_mem_separated cenv vars f₁ sp m₁)
    (hunbound : ∀ id sz, (id, sz) ∈ vars → PTree.get id e₁ = none)
    (hstack : match_callstack prog f₁ m₁ tm
      (.Frame (cenv_remove cenv vars) tf e₁ le te sp lo m₁.nextblock :: cs)
      m₁.nextblock tm.nextblock)
    (hinj : Mem.inject f₁ m₁ tm) :
    ∃ f₂, match_callstack prog f₂ m₂ tm
        (.Frame cenv tf e₂ le te sp lo m₂.nextblock :: cs)
        m₂.nextblock tm.nextblock ∧
      Mem.inject f₂ m₂ tm := by
  induction hallocVars generalizing f₁ with
  | alloc_variables_nil e m =>
      exact ⟨f₁, hstack, hinj⟩
  | alloc_variables_cons e m id sz vars m' b m₂ e₂ halloc htail ih =>
      cases hnorepet with
      | cons hnotin hnorepetTail =>
          obtain ⟨ofs, hcenv, haligned, hlofs, hhiofs⟩ :=
            hcompat id sz (List.mem_cons_self)
          have hdelta : 0 ≤ ofs ∧ ofs ≤ POfs.max_unsigned := by
            constructor
            · exact hlofs
            · have hmax : 0 ≤ max 0 sz := Int.le_max_left 0 sz
              omega
          have htarget : ∀ q k p, Mem.perm tm sp q k p →
              ofs = 0 ∨ (0 ≤ q ∧ q < POfs.max_unsigned) := by
            intro q k p hp
            by_cases hzero : ofs = 0
            · exact Or.inl hzero
            · right
              have hq := hstackSize q k p hp
              exact ⟨hq.1, by omega⟩
          have htargetPerm : ∀ q k p, 0 ≤ q → q < sz →
              Mem.perm tm sp (q + ofs) k p := by
            intro q k p hqlo hqhi
            apply hstackPerms (q + ofs) k p
            · omega
            · have hmax : sz ≤ max 0 sz := Int.le_max_right 0 sz
              omega
          have hnoOverlap : ∀ block delta q k p,
              f₁ block = some (sp, delta) → Mem.perm m block q k p →
              0 + ofs ≤ q + delta → q + delta < sz + ofs → False := by
            intro block delta q k p hmap hp hqlo hqhi
            exact hmemSeparated id sz ofs block delta q k p
              (List.mem_cons_self) hcenv hmap hp (by omega) hqhi
          obtain ⟨f', hinj', hincr, hnew, hother⟩ :=
            Mem.alloc_left_mapped_inject hinj halloc hvalid hdelta htarget
              htargetPerm (by simpa using haligned) hnoOverlap
          have hcompatTail : cenv_compat cenv vars tf.fn_stackspace := by
            intro id' sz' hmem
            exact hcompat id' sz' (List.mem_cons_of_mem _ hmem)
          have hseparatedTail : cenv_separated cenv vars := by
            intro id₁ sz₁ ofs₁ id₂ sz₂ ofs₂ hmem₁ hmem₂ hget₁ hget₂ hne
            exact hseparated id₁ sz₁ ofs₁ id₂ sz₂ ofs₂
              (List.mem_cons_of_mem _ hmem₁) (List.mem_cons_of_mem _ hmem₂)
              hget₁ hget₂ hne
          have hmemSeparatedTail : cenv_mem_separated cenv vars f' sp m' := by
            intro id' sz' ofs' block delta q k p hmem hcenv'
              hmap hp hqlo hqhi
            by_cases hb : block = b
            · subst block
              rw [hnew] at hmap
              have hpair : (sp, ofs) = (sp, delta) := Option.some.inj hmap
              have hdeltaEq : delta = ofs := (congrArg Prod.snd hpair).symm
              subst delta
              have hallocated := Mem.perm_alloc_3 m 0 sz m' b halloc q k p hp
              have hid : id ≠ id' := by
                intro heq
                subst id'
                apply hnotin
                exact List.mem_map.mpr ⟨(id, sz'), hmem, rfl⟩
              rcases hseparated id sz ofs id' sz' ofs'
                  (List.mem_cons_self) (List.mem_cons_of_mem _ hmem)
                  hcenv hcenv' hid with hleft | hright
              · omega
              · omega
            · have holdMap : f₁ block = some (sp, delta) := by
                rw [← hother block hb]
                exact hmap
              have holdPerm : Mem.perm m block q k p :=
                Mem.perm_alloc_4 m 0 sz m' b halloc block q k p hp hb
              exact hmemSeparated id' sz' ofs' block delta q k p
                (List.mem_cons_of_mem _ hmem) hcenv' holdMap holdPerm hqlo hqhi
          have hunboundTail : ∀ id' sz', (id', sz') ∈ vars →
              PTree.get id' (PTree.set id (b, sz) e) = none := by
            intro id' sz' hmem
            have hid : id' ≠ id := by
              intro heq
              subst id'
              exact hnotin (List.mem_map.mpr ⟨(id, sz'), hmem, rfl⟩)
            rw [PTree.gso id' id (b, sz) e hid]
            exact hunbound id' sz' (List.mem_cons_of_mem _ hmem)
          have hstack' : match_callstack prog f' m' tm
              (.Frame (cenv_remove cenv vars) tf (PTree.set id (b, sz) e)
                le te sp lo m'.nextblock :: cs) m'.nextblock tm.nextblock := by
            apply match_callstack_alloc_left (prog := prog)
              (cenv := cenv_remove cenv vars) hstack halloc
            · rw [cenv_remove_gso hnotin]
              exact hcenv
            · exact hincr
            · exact hnew
            · exact hother
            · exact hunbound id sz List.mem_cons_self
          exact ih hnorepetTail hcompatTail hseparatedTail hmemSeparatedTail
            hunboundTail hstack' hinj'

omit TRANSL in
/-- `Cminorgenproof.match_callstack_alloc_variables`. -/
theorem match_callstack_alloc_variables {tm₁ : Mem} {sp : Block}
    {tm₂ m₁ : Mem} {vars : List (Ident × Int)}
    {e : Csharpminor.env} {m₂ : Mem} {cenv : compilenv}
    {f₁ : Meminj} {cs : callstack} {fn : Cminor.Function}
    {le : Csharpminor.temp_env} {te : Cminor.env}
    (htargetAlloc : Mem.alloc tm₁ 0 fn.fn_stackspace = (tm₂, sp))
    (hrepresentable : fn.fn_stackspace ≤ POfs.max_unsigned)
    (hallocVars : Csharpminor.AllocVariables Csharpminor.empty_env m₁
      vars e m₂)
    (hnorepet : ListNorepet (vars.map Prod.fst))
    (hcompat : cenv_compat cenv vars fn.fn_stackspace)
    (hseparated : cenv_separated cenv vars)
    (hdomain : ∀ id ofs, PTree.get id cenv = some ofs →
      id ∈ vars.map Prod.fst)
    (hinj : Mem.inject f₁ m₁ tm₁)
    (hstack : match_callstack prog f₁ m₁ tm₁ cs
      m₁.nextblock tm₁.nextblock)
    (htemps : match_temps f₁ le te) :
    ∃ f₂, match_callstack prog f₂ m₂ tm₂
        (.Frame cenv fn e le te sp m₁.nextblock m₂.nextblock :: cs)
        m₂.nextblock tm₂.nextblock ∧
      Mem.inject f₂ m₂ tm₂ := by
  have hvalid : Mem.valid_block tm₂ sp :=
    Mem.valid_new_block tm₁ 0 fn.fn_stackspace tm₂ sp htargetAlloc
  have hstackSize : ∀ ofs k p, Mem.perm tm₂ sp ofs k p →
      0 ≤ ofs ∧ ofs < fn.fn_stackspace := by
    intro ofs k p hp
    exact Mem.perm_alloc_3 tm₁ 0 fn.fn_stackspace tm₂ sp
      htargetAlloc ofs k p hp
  have hstackPerms : ∀ ofs k p, 0 ≤ ofs → ofs < fn.fn_stackspace →
      Mem.perm tm₂ sp ofs k p := by
    intro ofs k p hlo hhi
    apply Mem.perm_implies tm₂ sp ofs k .Freeable p
    · exact Mem.perm_alloc_2 tm₁ 0 fn.fn_stackspace tm₂ sp
        htargetAlloc ofs k ⟨hlo, hhi⟩
    · exact .perm_F_any p
  have hmemSeparated : cenv_mem_separated cenv vars f₁ sp m₁ := by
    intro id sz ofs b delta ofs' k p hmem hcenv hmap hp hlo hhi
    exact Mem.fresh_block_alloc tm₁ 0 fn.fn_stackspace tm₂ sp
      htargetAlloc (Mem.valid_block_inject_2 hmap hinj)
  have hunbound : ∀ id sz, (id, sz) ∈ vars →
      PTree.get id Csharpminor.empty_env = none := by
    intro id sz hmem
    rfl
  have hcenvRemoved : ∀ id,
      PTree.get id (cenv_remove cenv vars) = none := by
    intro id
    by_cases hmem : id ∈ vars.map Prod.fst
    · exact cenv_remove_gss hmem
    · rw [cenv_remove_gso hmem]
      cases hget : PTree.get id cenv with
      | none => rfl
      | some ofs => exact False.elim (hmem (hdomain id ofs hget))
  have hstack' : match_callstack prog f₁ m₁ tm₂
      (.Frame (cenv_remove cenv vars) fn Csharpminor.empty_env le te sp
        m₁.nextblock m₁.nextblock :: cs) m₁.nextblock tm₂.nextblock :=
    match_callstack_alloc_right prog hstack htargetAlloc hinj htemps hcenvRemoved
  have hinj' : Mem.inject f₁ m₁ tm₂ :=
    Mem.alloc_right_inject hinj htargetAlloc
  exact match_callstack_alloc_variables_rec (prog := prog) hvalid
    hrepresentable hstackSize hstackPerms hallocVars hnorepet hcompat
    hseparated hmemSeparated hunbound hstack' hinj'

omit TRANSL in
/-- `Cminorgenproof.assign_variable_incr`. -/
theorem assign_variable_incr {id : Ident} {sz : Int} {cenv cenv' : compilenv}
    {stksz stksz' : Int}
    (hassign : assign_variable (cenv, stksz) (id, sz) = (cenv', stksz')) :
    stksz ≤ stksz' := by
  unfold assign_variable at hassign
  injection hassign with _ hsize
  rw [← hsize]
  have halign := align_le stksz (min_safe_alignment sz)
    (min_safe_alignment_pos sz)
  have hmax : 0 ≤ max 0 sz := Int.le_max_left 0 sz
  omega

omit TRANSL in
/-- `Cminorgenproof.assign_variables_incr`. -/
theorem assign_variables_incr {vars : List (Ident × Int)}
    {cenv cenv' : compilenv} {sz sz' : Int}
    (hassign : assign_variables (cenv, sz) vars = (cenv', sz')) :
    sz ≤ sz' := by
  induction vars generalizing cenv sz with
  | nil =>
      change (cenv, sz) = (cenv', sz') at hassign
      injection hassign with _ hsize
      omega
  | cons entry vars ih =>
      simp only [assign_variables, List.foldl_cons] at hassign
      rcases entry with ⟨id, size⟩
      cases hstep : assign_variable (cenv, sz) (id, size) with
      | mk nextEnv nextSize =>
          have htail : assign_variables (nextEnv, nextSize) vars =
              (cenv', sz') := by
            simpa [assign_variables, hstep] using hassign
          exact Int.le_trans (assign_variable_incr hstep)
            (ih (cenv := nextEnv) (sz := nextSize) htail)

omit TRANSL in
/-- `Cminorgenproof.inj_offset_aligned_block`. -/
theorem inj_offset_aligned_block (stacksize sz : Int) :
    Mem.inj_offset_aligned (align stacksize (min_safe_alignment sz)) sz := by
  unfold Mem.inj_offset_aligned
  exact align_divides stacksize (min_safe_alignment sz)
    (min_safe_alignment_pos sz)

omit TRANSL in
/-- `Cminorgenproof.inj_offset_aligned_block'`. -/
theorem inj_offset_aligned_block' (stacksize sz : Int) :
    Mem.inj_offset_aligned (align stacksize (min_safe_alignment sz)) (max 0 sz) := by
  unfold Mem.inj_offset_aligned
  have heq : min_safe_alignment (max 0 sz) = min_safe_alignment sz := by
    by_cases hsz : 0 ≤ sz
    · rw [Int.max_eq_right hsz]
    · have hle : sz ≤ 0 := by omega
      have hmax : max 0 sz = 0 := Int.max_eq_left hle
      rw [hmax]
      unfold min_safe_alignment
      rw [if_pos (by omega : (0 : Int) < 2), if_pos (by omega : sz < 2)]
  rw [heq]
  exact align_divides stacksize (min_safe_alignment sz)
    (min_safe_alignment_pos sz)

omit TRANSL in
/-- `Cminorgenproof.assign_variable_sound`. -/
theorem assign_variable_sound {cenv₁ : compilenv} {sz₁ : Int}
    {id : Ident} {sz : Int} {cenv₂ : compilenv} {sz₂ : Int}
    {vars : List (Ident × Int)}
    (hassign : assign_variable (cenv₁, sz₁) (id, sz) = (cenv₂, sz₂))
    (hnot : id ∉ vars.map Prod.fst) (hpos : 0 ≤ sz₁)
    (hcompat : cenv_compat cenv₁ vars sz₁)
    (hsep : cenv_separated cenv₁ vars) :
    cenv_compat cenv₂ (vars ++ [(id, sz)]) sz₂ ∧
      cenv_separated cenv₂ (vars ++ [(id, sz)]) := by
  unfold assign_variable at hassign
  injection hassign with hcenv hsize
  subst cenv₂
  subst sz₂
  let newOfs := align sz₁ (min_safe_alignment sz)
  have hle : sz₁ ≤ newOfs :=
    align_le sz₁ (min_safe_alignment sz) (min_safe_alignment_pos sz)
  have holdNe : ∀ id' size, (id', size) ∈ vars → id' ≠ id := by
    intro id' size hmem heq
    subst id'
    exact hnot (List.mem_map.mpr ⟨(id, size), hmem, rfl⟩)
  constructor
  · intro id' size hmem
    rcases List.mem_append.mp hmem with hold | hnew
    · rcases hcompat id' size hold with ⟨oldOfs, hget, haligned, hlo, hhi⟩
      refine ⟨oldOfs, ?_, haligned, hlo, ?_⟩
      · exact PTree.gso id' id newOfs cenv₁ (holdNe id' size hold) ▸ hget
      · have hmax : 0 ≤ max 0 sz := Int.le_max_left 0 sz
        omega
    · simp at hnew
      rcases hnew with ⟨hid, hsize⟩
      subst id'
      subst size
      refine ⟨newOfs, PTree.gss id newOfs cenv₁,
        inj_offset_aligned_block sz₁ sz, ?_, Int.le_refl _⟩
      exact Int.le_trans hpos hle
  · intro id₁ size₁ ofs₁ id₂ size₂ ofs₂ hmem₁ hmem₂
      hget₁ hget₂ hne
    rcases List.mem_append.mp hmem₁ with hold₁ | hnew₁ <;>
      rcases List.mem_append.mp hmem₂ with hold₂ | hnew₂
    · rw [PTree.gso id₁ id newOfs cenv₁ (holdNe id₁ size₁ hold₁)] at hget₁
      rw [PTree.gso id₂ id newOfs cenv₁ (holdNe id₂ size₂ hold₂)] at hget₂
      exact hsep id₁ size₁ ofs₁ id₂ size₂ ofs₂
        hold₁ hold₂ hget₁ hget₂ hne
    · simp at hnew₂
      rcases hnew₂ with ⟨hid, hsize⟩
      subst id₂
      subst size₂
      rw [PTree.gss] at hget₂
      injection hget₂ with heq
      subst ofs₂
      rw [PTree.gso id₁ id newOfs cenv₁
        (holdNe id₁ size₁ hold₁)] at hget₁
      rcases hcompat id₁ size₁ hold₁ with
        ⟨oldOfs, holdGet, _, _, holdHi⟩
      have hoff : ofs₁ = oldOfs := Option.some.inj (hget₁.symm.trans holdGet)
      subst ofs₁
      exact Or.inl (by
        have hsizeLe : size₁ ≤ max 0 size₁ := Int.le_max_right 0 size₁
        omega)
    · simp at hnew₁
      rcases hnew₁ with ⟨hid, hsize⟩
      subst id₁
      subst size₁
      rw [PTree.gss] at hget₁
      injection hget₁ with heq
      subst ofs₁
      rw [PTree.gso id₂ id newOfs cenv₁
        (holdNe id₂ size₂ hold₂)] at hget₂
      rcases hcompat id₂ size₂ hold₂ with
        ⟨oldOfs, holdGet, _, _, holdHi⟩
      have hoff : ofs₂ = oldOfs := Option.some.inj (hget₂.symm.trans holdGet)
      subst ofs₂
      exact Or.inr (by
        have hsizeLe : size₂ ≤ max 0 size₂ := Int.le_max_right 0 size₂
        omega)
    · simp at hnew₁ hnew₂
      rcases hnew₁ with ⟨hid₁, _⟩
      rcases hnew₂ with ⟨hid₂, _⟩
      exact False.elim (hne (hid₁.trans hid₂.symm))

omit TRANSL in
/-- `Cminorgenproof.assign_variables_sound`. -/
theorem assign_variables_sound {vars' : List (Ident × Int)}
    {cenv₁ : compilenv} {sz₁ : Int} {cenv₂ : compilenv} {sz₂ : Int}
    {vars : List (Ident × Int)}
    (hassign : assign_variables (cenv₁, sz₁) vars' = (cenv₂, sz₂))
    (hnr : ListNorepet (vars'.map Prod.fst ++ vars.map Prod.fst))
    (hpos : 0 ≤ sz₁) (hcompat : cenv_compat cenv₁ vars sz₁)
    (hsep : cenv_separated cenv₁ vars) :
    cenv_compat cenv₂ (vars ++ vars') sz₂ ∧
      cenv_separated cenv₂ (vars ++ vars') := by
  induction vars' generalizing cenv₁ sz₁ vars with
  | nil =>
      change (cenv₁, sz₁) = (cenv₂, sz₂) at hassign
      injection hassign with hc hs
      subst cenv₁
      subst sz₁
      simpa using And.intro hcompat hsep
  | cons entry rest ih =>
      rcases entry with ⟨id, size⟩
      simp only [List.map_cons, List.cons_append] at hnr
      cases hnr with
      | cons hnot hnrTail =>
          cases hstep : assign_variable (cenv₁, sz₁) (id, size) with
          | mk midEnv midSize =>
              have htailAssign : assign_variables (midEnv, midSize) rest =
                  (cenv₂, sz₂) := by
                simpa [assign_variables, hstep] using hassign
              have hnotVars : id ∉ vars.map Prod.fst := by
                intro hmem
                exact hnot (List.mem_append.mpr (Or.inr hmem))
              rcases assign_variable_sound hstep hnotVars hpos hcompat hsep with
                ⟨hcompatMid, hsepMid⟩
              have hnrSingleton : ListNorepet ([id] : List Ident) :=
                .cons (by simp) .nil
              have hdisjoint : ListDisjoint
                  (rest.map Prod.fst ++ vars.map Prod.fst) [id] := by
                intro x y hx hy heq
                simp only [List.mem_singleton] at hy
                subst y
                subst x
                exact hnot hx
              have hnrRec : ListNorepet
                  (rest.map Prod.fst ++ (vars ++ [(id, size)]).map Prod.fst) := by
                have happ := ListNorepet.append hnrTail hnrSingleton hdisjoint
                simpa [List.map_append, List.append_assoc] using happ
              have hposMid : 0 ≤ midSize := by
                exact Int.le_trans hpos (assign_variable_incr hstep)
              have hresult := ih htailAssign hnrRec hposMid hcompatMid hsepMid
              simpa [List.append_assoc] using hresult

omit TRANSL in
/-- `Cminorgenproof.permutation_norepet`. -/
theorem permutation_norepet {A : Type} {l l' : List A}
    (hperm : l.Perm l') (hnr : ListNorepet l) : ListNorepet l' := by
  induction hperm with
  | nil => exact hnr
  | cons x hperm ih =>
      cases hnr with
      | cons hnot htail =>
          exact .cons (fun hmem => hnot (hperm.mem_iff.mpr hmem)) (ih htail)
  | swap x y l =>
      cases hnr with
      | cons hy hrest =>
          cases hrest with
          | cons hx htail =>
              apply ListNorepet.cons
              · intro hmem
                rcases List.mem_cons.mp hmem with heq | hmem'
                · exact hy (by simp [heq])
                · exact hx hmem'
              · exact .cons (fun hmem => hy (List.mem_cons_of_mem x hmem)) htail
  | trans h₁ h₂ ih₁ ih₂ => exact ih₂ (ih₁ hnr)

omit TRANSL in
/-- `Cminorgenproof.build_compilenv_sound`. -/
theorem build_compilenv_sound {fn : Csharpminor.Function}
    {cenv : compilenv} {sz : Int}
    (hbuild : build_compilenv fn = (cenv, sz))
    (hnr : ListNorepet (fn.fn_vars.map Prod.fst)) :
    cenv_compat cenv fn.fn_vars sz ∧ cenv_separated cenv fn.fn_vars := by
  let sorted := VarSort.sort fn.fn_vars
  have hperm : sorted.Perm fn.fn_vars := by
    exact List.mergeSort_perm fn.fn_vars VarOrder.leb
  have hnrSorted : ListNorepet (sorted.map Prod.fst) := by
    apply permutation_norepet (hperm.map Prod.fst).symm hnr
  have hassign : assign_variables (PTree.empty Int, 0) sorted = (cenv, sz) := by
    simpa [build_compilenv, sorted] using hbuild
  have hsorted := assign_variables_sound hassign (vars := [])
    (by simpa using hnrSorted) (by omega)
    (by intro id size hmem; simp at hmem)
    (by intro id₁ sz₁ ofs₁ id₂ sz₂ ofs₂ hmem; simp at hmem)
  rcases hsorted with ⟨hcompat, hsep⟩
  constructor
  · intro id size hmem
    apply hcompat id size
    simpa using hperm.mem_iff.mpr hmem
  · intro id₁ sz₁ ofs₁ id₂ sz₂ ofs₂ hmem₁ hmem₂
      hget₁ hget₂ hne
    apply hsep id₁ sz₁ ofs₁ id₂ sz₂ ofs₂
      (by simpa using hperm.mem_iff.mpr hmem₁)
      (by simpa using hperm.mem_iff.mpr hmem₂)
      hget₁ hget₂ hne

omit TRANSL in
/-- `Cminorgenproof.assign_variables_domain`. -/
theorem assign_variables_domain {id : Ident} {vars : List (Ident × Int)}
    {state : compilenv × Int}
    (hfinal : PTree.get id (assign_variables state vars).1 ≠ none) :
    PTree.get id state.1 ≠ none ∨ id ∈ vars.map Prod.fst := by
  induction vars generalizing state with
  | nil =>
      left
      simpa [assign_variables] using hfinal
  | cons entry vars ih =>
      have hrec : PTree.get id (assign_variable state entry).1 ≠ none ∨
          id ∈ vars.map Prod.fst := by
        apply ih
        simpa [assign_variables] using hfinal
      rcases hrec with hmid | htail
      · rcases state with ⟨cenv, stacksize⟩
        rcases entry with ⟨entryId, size⟩
        unfold assign_variable at hmid
        simp only [PTree.gsspec] at hmid
        by_cases hid : id = entryId
        · right
          simp [hid]
        · left
          simpa [hid] using hmid
      · right
        exact List.mem_cons_of_mem entry.1 htail

omit TRANSL in
/-- `Cminorgenproof.build_compilenv_domain`. -/
theorem build_compilenv_domain {fn : Csharpminor.Function}
    {cenv : compilenv} {sz : Int} {id : Ident} {ofs : Int}
    (hbuild : build_compilenv fn = (cenv, sz))
    (hget : PTree.get id cenv = some ofs) :
    id ∈ fn.fn_vars.map Prod.fst := by
  let sorted := VarSort.sort fn.fn_vars
  have hassign : assign_variables (PTree.empty Int, 0) sorted = (cenv, sz) := by
    simpa [build_compilenv, sorted] using hbuild
  have hfinal : PTree.get id
      (assign_variables (PTree.empty Int, 0) sorted).1 ≠ none := by
    rw [hassign, hget]
    simp
  rcases assign_variables_domain hfinal with hempty | hsorted
  · exact False.elim (hempty rfl)
  · have hperm : sorted.Perm fn.fn_vars :=
      List.mergeSort_perm fn.fn_vars VarOrder.leb
    exact (hperm.map Prod.fst).mem_iff.mp hsorted

omit TRANSL in
/-- `Cminorgenproof.create_undef_temps_val`. -/
theorem create_undef_temps_val {id : Ident} {v : Val}
    {temps : List Ident}
    (hget : PTree.get id (Csharpminor.create_undef_temps temps) = some v) :
    id ∈ temps ∧ v = .Vundef := by
  induction temps with
  | nil => simp [Csharpminor.create_undef_temps] at hget
  | cons temp temps ih =>
      simp only [Csharpminor.create_undef_temps, PTree.gsspec] at hget
      by_cases hid : id = temp
      · simp only [if_pos hid] at hget
        have hv : v = .Vundef := Option.some.inj hget.symm
        exact ⟨by simp [hid], hv⟩
      · simp only [if_neg hid] at hget
        rcases ih hget with ⟨hmem, hv⟩
        exact ⟨List.mem_cons_of_mem temp hmem, hv⟩

omit TRANSL in
/-- `Cminorgenproof.set_params'`. -/
def set_params' : List Val → List Ident → Cminor.env → Cminor.env
  | v :: values, id :: ids, te => set_params' values ids (PTree.set id v te)
  | [], id :: ids, te => set_params' [] ids (PTree.set id .Vundef te)
  | _, [], te => te

omit TRANSL in
/-- `Cminorgenproof.bind_parameters_agree_rec`. -/
theorem bind_parameters_agree_rec {f : Meminj} {vars : List Ident}
    {vals tvals : List Val} {le₁ le₂ : Csharpminor.temp_env}
    {te : Cminor.env}
    (hbind : Csharpminor.bind_parameters vars vals le₁ = some le₂)
    (hinj : Val.inject_list f vals tvals) (hmatch : match_temps f le₁ te) :
    match_temps f le₂ (set_params' tvals vars te) := by
  induction vars generalizing vals tvals le₁ le₂ te with
  | nil =>
      cases vals with
      | nil =>
          simp only [Csharpminor.bind_parameters] at hbind
          cases hbind
          cases hinj
          exact hmatch
      | cons v vals => simp [Csharpminor.bind_parameters] at hbind
  | cons id vars ih =>
      cases vals with
      | nil => simp [Csharpminor.bind_parameters] at hbind
      | cons v vals =>
          cases hinj with
          | inject_list_cons hval hvals =>
              simp only [Csharpminor.bind_parameters] at hbind
              exact ih hbind hvals (match_temps_assign hmatch hval)

omit TRANSL in
/-- `Cminorgenproof.set_params'_outside`. -/
theorem set_params'_outside {id : Ident} {ids : List Ident}
    {values : List Val} {te : Cminor.env} (hnot : id ∉ ids) :
    PTree.get id (set_params' values ids te) = PTree.get id te := by
  induction ids generalizing values te with
  | nil => cases values <;> rfl
  | cons head ids ih =>
      have hhead : id ≠ head := by
        intro heq
        exact hnot (by simp [heq])
      have htail : id ∉ ids := fun hmem => hnot (List.mem_cons_of_mem head hmem)
      cases values with
      | nil =>
          simp only [set_params']
          rw [ih htail]
          exact PTree.gso id head .Vundef te hhead
      | cons value values =>
          simp only [set_params']
          rw [ih htail]
          exact PTree.gso id head value te hhead

omit TRANSL in
/-- `Cminorgenproof.set_params'_inside`. -/
theorem set_params'_inside {id : Ident} {ids : List Ident}
    {values : List Val} {te₁ te₂ : Cminor.env} (hmem : id ∈ ids) :
    PTree.get id (set_params' values ids te₁) =
      PTree.get id (set_params' values ids te₂) := by
  induction ids generalizing values te₁ te₂ with
  | nil => simp at hmem
  | cons head ids ih =>
      by_cases htail : id ∈ ids
      · cases values <;> simp only [set_params'] <;> exact ih htail
      · have hid : id = head := by
          rcases List.mem_cons.mp hmem with heq | hrest
          · exact heq
          · exact False.elim (htail hrest)
        subst head
        cases values with
        | nil =>
            simp only [set_params']
            rw [set_params'_outside htail, set_params'_outside htail,
              PTree.gss, PTree.gss]
        | cons value values =>
            simp only [set_params']
            rw [set_params'_outside htail, set_params'_outside htail,
              PTree.gss, PTree.gss]

omit TRANSL in
/-- `Cminorgenproof.set_params_set_params'`. -/
theorem set_params_set_params' {ids : List Ident} {values : List Val}
    (hnr : ListNorepet ids) (id : Ident) :
    PTree.get id (Cminor.set_params values ids) =
      PTree.get id (set_params' values ids (PTree.empty Val)) := by
  induction ids generalizing values with
  | nil => cases values <;> rfl
  | cons head ids ih =>
      cases hnr with
      | cons hhead htail =>
          cases values with
          | nil =>
              simp only [Cminor.set_params, set_params']
              by_cases hid : id = head
              · subst head
                rw [PTree.gss, set_params'_outside hhead, PTree.gss]
              · rw [PTree.gso id head Val.Vundef (Cminor.set_params [] ids) hid,
                  ih htail]
                by_cases hmem : id ∈ ids
                · exact set_params'_inside hmem
                · rw [set_params'_outside hmem, set_params'_outside hmem,
                    PTree.gso id head Val.Vundef (PTree.empty Val) hid]
          | cons value values =>
              simp only [Cminor.set_params, set_params']
              by_cases hid : id = head
              · subst head
                rw [PTree.gss, set_params'_outside hhead, PTree.gss]
              · rw [PTree.gso id head value _ hid, ih htail]
                by_cases hmem : id ∈ ids
                · exact set_params'_inside hmem
                · rw [set_params'_outside hmem, set_params'_outside hmem,
                    PTree.gso id head value _ hid]

omit TRANSL in
/-- `Cminorgenproof.set_locals_outside`. -/
theorem set_locals_outside {e : Cminor.env} {id : Ident}
    {ids : List Ident} (hnot : id ∉ ids) :
    PTree.get id (Cminor.set_locals ids e) = PTree.get id e := by
  induction ids with
  | nil => rfl
  | cons head ids ih =>
      simp only [Cminor.set_locals]
      rw [PTree.gso]
      · apply ih
        exact fun hmem => hnot (List.mem_cons_of_mem head hmem)
      · intro heq
        exact hnot (by simp [heq])

omit TRANSL in
/-- `Cminorgenproof.set_locals_inside`. -/
theorem set_locals_inside {e : Cminor.env} {id : Ident}
    {ids : List Ident} (hmem : id ∈ ids) :
    PTree.get id (Cminor.set_locals ids e) = some .Vundef := by
  induction ids with
  | nil => simp at hmem
  | cons head ids ih =>
      simp only [Cminor.set_locals, PTree.gsspec]
      by_cases hid : id = head
      · simp [hid]
      · simp only [if_neg hid]
        apply ih
        exact (List.mem_cons.mp hmem).resolve_left hid

omit TRANSL in
/-- `Cminorgenproof.set_locals_set_params'`. -/
theorem set_locals_set_params' {vars : List Ident} {values : List Val}
    {params : List Ident} (hnr : ListNorepet params)
    (hdisjoint : ListDisjoint params vars) (id : Ident) :
    PTree.get id (Cminor.set_locals vars (Cminor.set_params values params)) =
      PTree.get id (set_params' values params
        (Cminor.set_locals vars (PTree.empty Val))) := by
  by_cases hvar : id ∈ vars
  · have hparam : id ∉ params :=
      ListDisjoint.notin (ListDisjoint.symm hdisjoint) hvar
    rw [set_locals_inside hvar, set_params'_outside hparam,
      set_locals_inside hvar]
  · rw [set_locals_outside hvar, set_params_set_params' hnr id]
    by_cases hparam : id ∈ params
    · exact set_params'_inside hparam
    · rw [set_params'_outside hparam, set_params'_outside hparam,
        set_locals_outside hvar]

omit TRANSL in
/-- `Cminorgenproof.bind_parameters_agree`. -/
theorem bind_parameters_agree {f : Meminj} {params temps : List Ident}
    {vals tvals : List Val} {le : Csharpminor.temp_env}
    (hbind : Csharpminor.bind_parameters params vals
      (Csharpminor.create_undef_temps temps) = some le)
    (hinj : Val.inject_list f vals tvals) (hnr : ListNorepet params)
    (hdisjoint : ListDisjoint params temps) :
    match_temps f le
      (Cminor.set_locals temps (Cminor.set_params tvals params)) := by
  have hinitial : match_temps f (Csharpminor.create_undef_temps temps)
      (Cminor.set_locals temps (PTree.empty Val)) := by
    intro id v hget
    rcases create_undef_temps_val hget with ⟨hmem, hv⟩
    subst v
    exact ⟨.Vundef, set_locals_inside hmem, .val_inject_undef .Vundef⟩
  have hrec := bind_parameters_agree_rec hbind hinj hinitial
  intro id v hget
  rcases hrec id v hget with ⟨tv, htget, htinj⟩
  refine ⟨tv, ?_, htinj⟩
  rw [set_locals_set_params' hnr hdisjoint id]
  exact htget

omit TRANSL in
/-- `Cminorgenproof.match_callstack_function_entry`. -/
theorem match_callstack_function_entry {fn : Csharpminor.Function}
    {cenv : compilenv} {tf : Cminor.Function} {m : Mem}
    {e : Csharpminor.env} {m' tm tm' : Mem} {sp : Block}
    {f : Meminj} {cs : callstack} {args targs : List Val}
    {le : Csharpminor.temp_env}
    (hbuild : build_compilenv fn = (cenv, tf.fn_stackspace))
    (hrepresentable : tf.fn_stackspace ≤ POfs.max_unsigned)
    (hnorepetVars : ListNorepet (fn.fn_vars.map Prod.fst))
    (hnorepetParams : ListNorepet fn.fn_params)
    (hdisjoint : ListDisjoint fn.fn_params fn.fn_temps)
    (hallocVars : Csharpminor.AllocVariables Csharpminor.empty_env m
      fn.fn_vars e m')
    (hbind : Csharpminor.bind_parameters fn.fn_params args
      (Csharpminor.create_undef_temps fn.fn_temps) = some le)
    (hargs : Val.inject_list f args targs)
    (htargetAlloc : Mem.alloc tm 0 tf.fn_stackspace = (tm', sp))
    (hstack : match_callstack prog f m tm cs m.nextblock tm.nextblock)
    (hinj : Mem.inject f m tm) :
    let te := Cminor.set_locals fn.fn_temps
      (Cminor.set_params targs fn.fn_params)
    ∃ f', match_callstack prog f' m' tm'
        (.Frame cenv tf e le te sp m.nextblock m'.nextblock :: cs)
        m'.nextblock tm'.nextblock ∧
      Mem.inject f' m' tm' := by
  dsimp only
  obtain ⟨hcompat, hseparated⟩ :=
    build_compilenv_sound hbuild hnorepetVars
  apply match_callstack_alloc_variables (prog := prog) htargetAlloc
    hrepresentable hallocVars hnorepetVars hcompat hseparated
  · intro id ofs hget
    exact build_compilenv_domain hbuild hget
  · exact hinj
  · exact hstack
  · exact bind_parameters_agree hbind hargs hnorepetParams hdisjoint

omit TRANSL in
/-- `Cminorgenproof.val_inject_val_of_bool`. -/
theorem val_inject_val_of_bool (f : Meminj) (b : Bool) :
    Val.inject f (Val.of_bool b) (Val.of_bool b) := by
  cases b <;> exact .inject_int _

omit TRANSL in
/-- `Cminorgenproof.val_inject_val_of_optbool`. -/
theorem val_inject_val_of_optbool (f : Meminj) (ob : Option Bool) :
    Val.inject f (Val.of_optbool ob) (Val.of_optbool ob) := by
  cases ob with
  | none => exact .val_inject_undef _
  | some b => cases b <;> exact .inject_int _

omit TRANSL in
/-- `Cminorgenproof.eval_unop_compat`. -/
theorem eval_unop_compat {f : Meminj} {op : Cminor.UnaryOperation}
    {v₁ tv₁ v : Val} (heval : Csharpminor.eval_unop op v₁ = some v)
    (hinj : Val.inject f v₁ tv₁) :
    ∃ tv, Csharpminor.eval_unop op tv₁ = some tv ∧ Val.inject f v tv := by
  cases op <;> cases hinj <;>
    simp_all [Cminor.eval_unop, Val.zero_ext, Val.sign_ext, Val.negint,
      Val.notint, Val.negf, Val.absf, Val.negfs, Val.absfs,
      Val.singleoffloat, Val.floatofsingle, Val.intoffloat,
      Val.intuoffloat, Val.floatofint, Val.floatofintu, Val.intofsingle,
      Val.intuofsingle, Val.singleofint, Val.singleofintu, Val.negl,
      Val.notl, Val.loword, Val.longofint, Val.longofintu,
      Val.longoffloat, Val.longuoffloat, Val.floatoflong,
      Val.floatoflongu, Val.longofsingle, Val.longuofsingle,
      Val.singleoflong, Val.singleoflongu, Option.map]
  all_goals
    try split at heval <;> simp_all
  all_goals
    subst v
    first
    | exact .val_inject_undef _
    | exact .inject_int _
    | exact .inject_long _
    | exact .inject_float _
    | exact .inject_single _

omit TRANSL in
private theorem cmpu_bool_inject_mem {f : Meminj} {m tm : Mem}
    {c : Comparison} {v₁ v₂ tv₁ tv₂ : Val} {b : Bool}
    (hmem : Mem.inject f m tm) (hinj₁ : Val.inject f v₁ tv₁)
    (hinj₂ : Val.inject f v₂ tv₂)
    (heval : Val.cmpu_bool (Mem.valid_pointer m) c v₁ v₂ = some b) :
    Val.cmpu_bool (Mem.valid_pointer tm) c tv₁ tv₂ = some b := by
  apply Val.cmpu_bool_inject f (Mem.valid_pointer m)
    (Mem.valid_pointer tm) c v₁ v₂ tv₁ tv₂ b
  · intro b₁ ofs b₂ delta hmap hp
    exact Mem.valid_pointer_inject_val hmem hp
      (.inject_ptr b₁ ofs b₂ (POfs.add ofs (POfs.repr delta)) delta hmap rfl)
  · intro b₁ ofs b₂ delta hmap hp
    exact Mem.weak_valid_pointer_inject_val hmem hp
      (.inject_ptr b₁ ofs b₂ (POfs.add ofs (POfs.repr delta)) delta hmap rfl)
  · intro b₁ ofs b₂ delta hmap hp
    exact Mem.weak_valid_pointer_inject_no_overflow hmem hp hmap
  · intro b₁ ofs₁ b₂ ofs₂ tb₁ delta₁ tb₂ delta₂ hne hp₁ hp₂
      hmap₁ hmap₂
    exact Mem.different_pointers_inject hmem hne hp₁ hp₂ hmap₁ hmap₂
  · exact hinj₁
  · exact hinj₂
  · exact heval

omit TRANSL in
private theorem cmplu_bool_inject_mem {f : Meminj} {m tm : Mem}
    {c : Comparison} {v₁ v₂ tv₁ tv₂ : Val} {b : Bool}
    (hmem : Mem.inject f m tm) (hinj₁ : Val.inject f v₁ tv₁)
    (hinj₂ : Val.inject f v₂ tv₂)
    (heval : Val.cmplu_bool (Mem.valid_pointer m) c v₁ v₂ = some b) :
    Val.cmplu_bool (Mem.valid_pointer tm) c tv₁ tv₂ = some b := by
  apply Val.cmplu_bool_inject f (Mem.valid_pointer m)
    (Mem.valid_pointer tm) c v₁ v₂ tv₁ tv₂ b
  · intro b₁ ofs b₂ delta hmap hp
    exact Mem.valid_pointer_inject_val hmem hp
      (.inject_ptr b₁ ofs b₂ (POfs.add ofs (POfs.repr delta)) delta hmap rfl)
  · intro b₁ ofs b₂ delta hmap hp
    exact Mem.weak_valid_pointer_inject_val hmem hp
      (.inject_ptr b₁ ofs b₂ (POfs.add ofs (POfs.repr delta)) delta hmap rfl)
  · intro b₁ ofs b₂ delta hmap hp
    exact Mem.weak_valid_pointer_inject_no_overflow hmem hp hmap
  · intro b₁ ofs₁ b₂ ofs₂ tb₁ delta₁ tb₂ delta₂ hne hp₁ hp₂
      hmap₁ hmap₂
    exact Mem.different_pointers_inject hmem hne hp₁ hp₂ hmap₁ hmap₂
  · exact hinj₁
  · exact hinj₂
  · exact heval

omit TRANSL in
/-- `Cminorgenproof.eval_binop_compat`. -/
theorem eval_binop_compat {f : Meminj} {op : Cminor.BinaryOperation}
    {v₁ tv₁ v₂ tv₂ v : Val} {m tm : Mem}
    (heval : Csharpminor.eval_binop op v₁ v₂ m = some v)
    (hinj₁ : Val.inject f v₁ tv₁) (hinj₂ : Val.inject f v₂ tv₂)
    (hmem : Mem.inject f m tm) :
    ∃ tv, Csharpminor.eval_binop op tv₁ tv₂ tm = some tv ∧
      Val.inject f v tv := by
  cases op <;> simp only [Csharpminor.eval_binop, Cminor.eval_binop] at heval ⊢
  case Oadd =>
    cases heval
    exact ⟨_, rfl, Val.add_inject f v₁ tv₁ v₂ tv₂ hinj₁ hinj₂⟩
  case Osub =>
    cases heval
    exact ⟨_, rfl, Val.sub_inject f v₁ tv₁ v₂ tv₂ hinj₁ hinj₂⟩
  case Oaddl =>
    cases heval
    exact ⟨_, rfl, Val.addl_inject f v₁ tv₁ v₂ tv₂ hinj₁ hinj₂⟩
  case Osubl =>
    cases heval
    exact ⟨_, rfl, Val.subl_inject f v₁ tv₁ v₂ tv₂ hinj₁ hinj₂⟩
  case Ocmp c =>
    cases heval
    cases hcmp : Val.cmp_bool c v₁ v₂ with
    | none =>
        exact ⟨Val.cmp c tv₁ tv₂, rfl, by
          unfold Val.cmp
          rw [hcmp]
          exact .val_inject_undef _⟩
    | some b =>
        have hcmp' := Val.cmp_bool_inject f c v₁ v₂ tv₁ tv₂ b
          hinj₁ hinj₂ hcmp
        refine ⟨Val.cmp c tv₁ tv₂, rfl, ?_⟩
        unfold Val.cmp
        rw [hcmp, hcmp']
        exact val_inject_val_of_optbool f (some b)
  case Ocmpu c =>
    cases heval
    cases hcmp : Val.cmpu_bool (Mem.valid_pointer m) c v₁ v₂ with
    | none =>
        exact ⟨Val.cmpu (Mem.valid_pointer tm) c tv₁ tv₂, rfl, by
          unfold Val.cmpu
          rw [hcmp]
          exact .val_inject_undef _⟩
    | some b =>
        have hcmp' := cmpu_bool_inject_mem hmem hinj₁ hinj₂ hcmp
        refine ⟨Val.cmpu (Mem.valid_pointer tm) c tv₁ tv₂, rfl, ?_⟩
        unfold Val.cmpu
        rw [hcmp, hcmp']
        exact val_inject_val_of_optbool f (some b)
  case Ocmplu c =>
    unfold Val.cmplu at heval ⊢
    cases hcmp : Val.cmplu_bool (Mem.valid_pointer m) c v₁ v₂ with
    | none => simp [hcmp] at heval
    | some b =>
        have hcmp' := cmplu_bool_inject_mem hmem hinj₁ hinj₂ hcmp
        simp only [hcmp, Option.map] at heval
        cases heval
        exact ⟨Val.of_bool b, by simp [hcmp'], val_inject_val_of_bool f b⟩
  all_goals
    cases hinj₁ <;> cases hinj₂ <;>
      simp_all [Val.mul, Val.divs, Val.divu, Val.mods, Val.modu, Val.and,
        Val.or, Val.xor, Val.shl, Val.shr, Val.shru, Val.addf, Val.subf,
        Val.mulf, Val.divf, Val.addfs, Val.subfs, Val.mulfs, Val.divfs,
        Val.mull, Val.divls, Val.divlu, Val.modls, Val.modlu, Val.andl,
        Val.orl, Val.xorl, Val.shll, Val.shrl, Val.shrlu, Val.cmpf,
        Val.cmpfs, Val.cmpl, Val.cmpf_bool, Val.cmpfs_bool,
        Val.cmpl_bool, Val.of_optbool, Val.of_bool, Option.map]
  all_goals
    try split at heval <;> simp_all
  all_goals
    first
    | subst v
    | (rcases heval with ⟨_, hv⟩; subst v)
  all_goals
    first
    | exact .val_inject_undef _
    | exact .inject_int _
    | exact .inject_long _
    | exact .inject_float _
    | exact .inject_single _
    | (split <;>
        first
        | exact .val_inject_undef _
        | exact .inject_int _
        | exact .inject_long _)

/-- `Cminorgenproof.var_addr_correct`. -/
theorem var_addr_correct {cenv : compilenv} {id : Ident} {f : Meminj}
    {tf : Cminor.Function} {e : Csharpminor.env}
    {le : Csharpminor.temp_env} {te : Cminor.env} {sp lo hi : Block}
    {m : Mem} {cs : callstack} {tm : Mem} {b : Block}
    (hmatch : match_callstack prog f m tm
      (.Frame cenv tf e le te sp lo hi :: cs) m.nextblock tm.nextblock)
    (haddr : Csharpminor.EvalVarAddr (ge prog) e id b) :
    ∃ tv, Cminor.EvalExpr (tge tprog) (.Vptr sp POfs.zero) te tm
        (var_addr cenv id) tv ∧
      Val.inject f (.Vptr b POfs.zero) tv := by
  have henv : match_env f cenv e sp lo hi := by
    cases hmatch <;> assumption
  have hvar := henv.me_vars id
  cases haddr with
  | eval_var_addr_local sz hget =>
      rw [hget] at hvar
      cases hcenv : PTree.get id cenv with
      | none =>
          rw [hcenv] at hvar
          cases hvar
      | some ofs =>
          rw [hcenv] at hvar
          cases hvar with
          | match_var_local _ _ _ hinj =>
              refine ⟨.Vptr sp (POfs.repr ofs), ?_, hinj⟩
              simp only [var_addr, hcenv]
              apply Cminor.EvalExpr.eval_Econst
              change some (Val.Vptr sp (POfs.add POfs.zero (POfs.repr ofs))) =
                some (Val.Vptr sp (POfs.repr ofs))
              congr 2
              change I64.add I64.zero (I64.repr ofs) = I64.repr ofs
              exact I64.add_zero_l _
  | eval_var_addr_global hlocal hsymbol =>
      rw [hlocal] at hvar
      have hcenv : PTree.get id cenv = none := by
        cases hget : PTree.get id cenv with
        | none => rfl
        | some ofs =>
            rw [hget] at hvar
            cases hvar
      obtain ⟨bound, hglobal⟩ := match_callstack_match_globalenvs prog hmatch
      cases hglobal with
      | intro hdomain _ hsymbols _ _ =>
          refine ⟨.Vptr b POfs.zero, ?_, ?_⟩
          · simp only [var_addr, hcenv]
            apply Cminor.EvalExpr.eval_Econst
            simp [Cminor.eval_constant, Genv.symbol_address,
              symbols_preserved prog tprog TRANSL id, hsymbol]
          · exact .inject_ptr b POfs.zero b POfs.zero 0
              (hdomain b (hsymbols id b hsymbol)) (by
                change POfs.zero = POfs.add POfs.zero POfs.zero
                exact (POfs.add_zero POfs.zero).symm)

omit TRANSL in
/-- `Cminorgenproof.bool_of_val_inject`. -/
theorem bool_of_val_inject {f : Meminj} {v tv : Val} {b : Bool}
    (hbool : Val.bool_of_val v b) (hinj : Val.inject f v tv) :
    Val.bool_of_val tv b := by
  cases hbool with
  | bool_of_val_int n =>
      cases hinj with
      | inject_int _ => exact .bool_of_val_int n

omit TRANSL in
/-- `Cminorgenproof.transl_constant_correct`. -/
theorem transl_constant_correct {f : Meminj} {sp : Val}
    {cst : Csharpminor.Constant} {v : Val}
    (heval : Csharpminor.eval_constant cst = some v) :
    ∃ tv, Cminor.eval_constant (tge tprog) sp (transl_constant cst) = some tv ∧
      Val.inject f v tv := by
  cases cst <;> simp [Csharpminor.eval_constant] at heval
  · subst v
    exact ⟨_, rfl, .inject_int _⟩
  · subst v
    exact ⟨_, rfl, .inject_float _⟩
  · subst v
    exact ⟨_, rfl, .inject_single _⟩
  · subst v
    exact ⟨_, rfl, .inject_long _⟩

/-- `Cminorgenproof.transl_expr_correct`. -/
theorem transl_expr_correct {f : Meminj} {m tm : Mem} {cenv : compilenv}
    {tf : Cminor.Function} {e : Csharpminor.env}
    {le : Csharpminor.temp_env} {te : Cminor.env} {sp lo hi : Block}
    {cs : callstack} (hinj : Mem.inject f m tm)
    (hmatch : match_callstack prog f m tm
      (.Frame cenv tf e le te sp lo hi :: cs) m.nextblock tm.nextblock)
    {a : Csharpminor.Expr} {v : Val}
    (heval : Csharpminor.EvalExpr (ge prog) e le m a v)
    {ta : Cminor.Expr} (htrans : transl_expr cenv a = .ok ta) :
    ∃ tv, Cminor.EvalExpr (tge tprog) (.Vptr sp POfs.zero) te tm ta tv ∧
      Val.inject f v tv := by
  induction heval generalizing ta with
  | eval_Evar hget =>
      simp only [transl_expr] at htrans
      cases htrans
      have htemps : match_temps f le te := by
        cases hmatch <;> assumption
      obtain ⟨tv, htget, htinj⟩ := htemps _ _ hget
      exact ⟨tv, .eval_Evar htget, htinj⟩
  | eval_Eaddrof haddr =>
      simp only [transl_expr] at htrans
      cases htrans
      exact var_addr_correct prog tprog TRANSL hmatch haddr
  | eval_Econst hevalConst =>
      simp only [transl_expr] at htrans
      cases htrans
      obtain ⟨tv, htconst, htinj⟩ :=
        transl_constant_correct (tprog := tprog) hevalConst
      exact ⟨tv, .eval_Econst htconst, htinj⟩
  | eval_Eunop harg hop ih =>
      simp only [transl_expr] at htrans
      obtain ⟨targ, htr, hret⟩ := Res.bind_inversion htrans
      cases hret
      obtain ⟨tv₁, harg', hinj₁⟩ := ih htr
      obtain ⟨tv, hop', hinj'⟩ := eval_unop_compat hop hinj₁
      exact ⟨tv, .eval_Eunop harg' hop', hinj'⟩
  | eval_Ebinop harg₁ harg₂ hop ih₁ ih₂ =>
      simp only [transl_expr] at htrans
      obtain ⟨targ₁, htr₁, hrest⟩ := Res.bind_inversion htrans
      obtain ⟨targ₂, htr₂, hret⟩ := Res.bind_inversion hrest
      cases hret
      obtain ⟨tv₁, harg₁', hinj₁⟩ := ih₁ htr₁
      obtain ⟨tv₂, harg₂', hinj₂⟩ := ih₂ htr₂
      obtain ⟨tv, hop', hinj'⟩ := eval_binop_compat hop hinj₁ hinj₂ hinj
      exact ⟨tv, .eval_Ebinop harg₁' harg₂' hop', hinj'⟩
  | eval_Eload haddr hload ih =>
      simp only [transl_expr] at htrans
      obtain ⟨taddr, htr, hret⟩ := Res.bind_inversion htrans
      cases hret
      obtain ⟨tvaddr, haddr', hinjAddr⟩ := ih htr
      obtain ⟨tv, hload', hinj'⟩ := Mem.loadv_inject hinj hload hinjAddr
      exact ⟨tv, .eval_Eload haddr' hload', hinj'⟩

/-- `Cminorgenproof.transl_exprlist_correct`. -/
theorem transl_exprlist_correct {f : Meminj} {m tm : Mem}
    {cenv : compilenv} {tf : Cminor.Function} {e : Csharpminor.env}
    {le : Csharpminor.temp_env} {te : Cminor.env} {sp lo hi : Block}
    {cs : callstack} (hinj : Mem.inject f m tm)
    (hmatch : match_callstack prog f m tm
      (.Frame cenv tf e le te sp lo hi :: cs) m.nextblock tm.nextblock)
    {args : List Csharpminor.Expr} {values : List Val}
    (heval : Csharpminor.EvalExprList (ge prog) e le m args values)
    {targs : List Cminor.Expr} (htrans : transl_exprlist cenv args = .ok targs) :
    ∃ tvalues, Cminor.EvalExprList (tge tprog) (.Vptr sp POfs.zero) te tm
        targs tvalues ∧ Val.inject_list f values tvalues := by
  induction heval generalizing targs with
  | eval_Enil =>
      simp only [transl_exprlist] at htrans
      cases htrans
      exact ⟨[], .eval_Enil, .inject_list_nil⟩
  | eval_Econs harg hargs ih =>
      simp only [transl_exprlist] at htrans
      obtain ⟨targ, htrArg, hrest⟩ := Res.bind_inversion htrans
      obtain ⟨targsTail, htrArgs, hret⟩ := Res.bind_inversion hrest
      cases hret
      obtain ⟨tv, harg', hinjArg⟩ :=
        transl_expr_correct prog tprog TRANSL hinj hmatch harg htrArg
      obtain ⟨tvalues, hargs', hinjArgs⟩ := ih htrArgs
      exact ⟨tv :: tvalues, .eval_Econs harg' hargs',
        .inject_list_cons hinjArg hinjArgs⟩

/-! ## Semantic preservation for statements and functions -/

/-- `Cminorgenproof.match_cont`. -/
inductive match_cont :
    Csharpminor.Cont → Cminor.Cont → compilenv → exit_env → callstack → Prop where
  | match_Kstop (cenv : compilenv) (xenv : exit_env) :
      match_cont .Kstop .Kstop cenv xenv []
  | match_Kseq {s : Csharpminor.Stmt} {k : Csharpminor.Cont}
      {ts : Cminor.Stmt} {tk : Cminor.Cont} {cenv : compilenv}
      {xenv : exit_env} {cs : callstack}
      (htrans : transl_stmt cenv xenv s = .ok ts)
      (hcont : match_cont k tk cenv xenv cs) :
      match_cont (.Kseq s k) (.Kseq ts tk) cenv xenv cs
  | match_Kseq2 {s₁ s₂ : Csharpminor.Stmt} {k : Csharpminor.Cont}
      {ts₁ : Cminor.Stmt} {tk : Cminor.Cont} {cenv : compilenv}
      {xenv : exit_env} {cs : callstack}
      (htrans : transl_stmt cenv xenv s₁ = .ok ts₁)
      (hcont : match_cont (.Kseq s₂ k) tk cenv xenv cs) :
      match_cont (.Kseq (.Sseq s₁ s₂) k) (.Kseq ts₁ tk) cenv xenv cs
  | match_Kblock {k : Csharpminor.Cont} {tk : Cminor.Cont}
      {cenv : compilenv} {xenv : exit_env} {cs : callstack}
      (hcont : match_cont k tk cenv xenv cs) :
      match_cont (.Kblock k) (.Kblock tk) cenv (true :: xenv) cs
  | match_Kblock2 {k : Csharpminor.Cont} {tk : Cminor.Cont}
      {cenv : compilenv} {xenv : exit_env} {cs : callstack}
      (hcont : match_cont k tk cenv xenv cs) :
      match_cont k (.Kblock tk) cenv (false :: xenv) cs
  | match_Kcall {optid : Option Ident} {fn : Csharpminor.Function}
      {e : Csharpminor.env} {le : Csharpminor.temp_env} {k : Csharpminor.Cont}
      {tfn : Cminor.Function} {sp : Block} {te : Cminor.env}
      {tk : Cminor.Cont} {cenv : compilenv} {xenv : exit_env}
      {lo hi : Block} {cs : callstack} {sz : Int} {cenv' : compilenv}
      (htrans : transl_funbody cenv sz fn = .ok tfn)
      (hcont : match_cont k tk cenv xenv cs) :
      match_cont (.Kcall optid fn e le k)
        (.Kcall optid tfn (.Vptr sp POfs.zero) te tk) cenv' []
        (.Frame cenv tfn e le te sp lo hi :: cs)

/-- `Cminorgenproof.match_states`. -/
inductive match_states : Csharpminor.State → Cminor.State → Prop where
  | match_state {fn : Csharpminor.Function} {s : Csharpminor.Stmt}
      {k : Csharpminor.Cont} {e : Csharpminor.env}
      {le : Csharpminor.temp_env} {m : Mem} {tfn : Cminor.Function}
      {ts : Cminor.Stmt} {tk : Cminor.Cont} {sp : Block} {te : Cminor.env}
      {tm : Mem} {cenv : compilenv} {xenv : exit_env} {f : Meminj}
      {lo hi : Block} {cs : callstack} {sz : Int}
      (htransFn : transl_funbody cenv sz fn = .ok tfn)
      (htrans : transl_stmt cenv xenv s = .ok ts)
      (hinj : Mem.inject f m tm)
      (hstack : match_callstack prog f m tm
        (.Frame cenv tfn e le te sp lo hi :: cs) m.nextblock tm.nextblock)
      (hcont : match_cont k tk cenv xenv cs) :
      match_states (.State fn s k e le m)
        (.State tfn ts tk (.Vptr sp POfs.zero) te tm)
  | match_state_seq {fn : Csharpminor.Function} {s₁ s₂ : Csharpminor.Stmt}
      {k : Csharpminor.Cont} {e : Csharpminor.env}
      {le : Csharpminor.temp_env} {m : Mem} {tfn : Cminor.Function}
      {ts₁ : Cminor.Stmt} {tk : Cminor.Cont} {sp : Block} {te : Cminor.env}
      {tm : Mem} {cenv : compilenv} {xenv : exit_env} {f : Meminj}
      {lo hi : Block} {cs : callstack} {sz : Int}
      (htransFn : transl_funbody cenv sz fn = .ok tfn)
      (htrans : transl_stmt cenv xenv s₁ = .ok ts₁)
      (hinj : Mem.inject f m tm)
      (hstack : match_callstack prog f m tm
        (.Frame cenv tfn e le te sp lo hi :: cs) m.nextblock tm.nextblock)
      (hcont : match_cont (.Kseq s₂ k) tk cenv xenv cs) :
      match_states (.State fn (.Sseq s₁ s₂) k e le m)
        (.State tfn ts₁ tk (.Vptr sp POfs.zero) te tm)
  | match_callstate {fd : Csharpminor.fundef} {args : List Val}
      {k : Csharpminor.Cont} {m : Mem} {tfd : Cminor.fundef}
      {targs : List Val} {tk : Cminor.Cont} {tm : Mem} {f : Meminj}
      {cs : callstack} {cenv : compilenv}
      (htrans : transl_fundef fd = .ok tfd)
      (hinj : Mem.inject f m tm)
      (hstack : match_callstack prog f m tm cs m.nextblock tm.nextblock)
      (hcont : match_cont k tk cenv [] cs)
      (hcall : Csharpminor.is_call_cont k)
      (hargs : Val.inject_list f args targs) :
      match_states (.Callstate fd args k m) (.Callstate tfd targs tk tm)
  | match_returnstate {v : Val} {k : Csharpminor.Cont} {m : Mem}
      {tv : Val} {tk : Cminor.Cont} {tm : Mem} {f : Meminj}
      {cs : callstack} {cenv : compilenv}
      (hinj : Mem.inject f m tm)
      (hstack : match_callstack prog f m tm cs m.nextblock tm.nextblock)
      (hcont : match_cont k tk cenv [] cs)
      (hresult : Val.inject f v tv) :
      match_states (.Returnstate v k m) (.Returnstate tv tk tm)

omit TRANSL in
/-- `Cminorgenproof.val_inject_function_pointer`. -/
theorem val_inject_function_pointer {bound : Block} {v : Val}
    {fd : Csharpminor.fundef} {f : Meminj} {tv : Val}
    (hfind : Genv.find_funct (ge prog) v = some fd)
    (hglobal : match_globalenvs prog f bound) (hinj : Val.inject f v tv) :
    tv = v := by
  obtain ⟨b, rfl⟩ := Genv.find_funct_inv hfind
  rw [Genv.find_funct_find_funct_ptr] at hfind
  have hmap : f b = some (b, 0) := by
    cases hglobal with
    | intro hdomain _ _ hfunctions _ =>
        exact hdomain b (hfunctions b fd hfind)
  cases hinj with
  | inject_ptr _ _ b' ofs' delta hmap' heq =>
      rw [hmap] at hmap'
      have hpair : (b, 0) = (b', delta) := Option.some.inj hmap'
      cases hpair
      rw [show POfs.repr 0 = POfs.zero by decide, POfs.add_zero] at heq
      subst ofs'
      rfl

omit TRANSL in
/-- `Cminorgenproof.match_call_cont`. -/
theorem match_call_cont {k : Csharpminor.Cont} {tk : Cminor.Cont}
    {cenv : compilenv} {xenv : exit_env} {cs : callstack}
    (hcont : match_cont k tk cenv xenv cs) :
    match_cont (Csharpminor.call_cont k) (Cminor.call_cont tk) cenv [] cs := by
  induction hcont with
  | match_Kstop cenv _ => exact .match_Kstop cenv []
  | match_Kseq _ _ ih => simpa [Csharpminor.call_cont, Cminor.call_cont] using ih
  | match_Kseq2 _ _ ih => simpa [Csharpminor.call_cont, Cminor.call_cont] using ih
  | match_Kblock _ ih => simpa [Csharpminor.call_cont, Cminor.call_cont] using ih
  | match_Kblock2 _ ih => simpa [Csharpminor.call_cont, Cminor.call_cont] using ih
  | match_Kcall htrans hinner _ =>
      exact .match_Kcall htrans hinner

variable [ExternalCalls]

omit TRANSL in
/-- `Cminorgenproof.match_is_call_cont`. -/
theorem match_is_call_cont {tfn : Cminor.Function} {te : Cminor.env}
    {sp : Val} {tm : Mem} {k : Csharpminor.Cont} {tk : Cminor.Cont}
    {cenv : compilenv} {xenv : exit_env} {cs : callstack}
    (hcont : match_cont k tk cenv xenv cs)
    (hcall : Csharpminor.is_call_cont k) :
    ∃ tk', Smallstep.Star Cminor.Step (tge tprog)
        (Cminor.State.State tfn .Sskip tk sp te tm) E0
        (Cminor.State.State tfn .Sskip tk' sp te tm) ∧
      Cminor.is_call_cont tk' ∧ match_cont k tk' cenv [] cs := by
  induction hcont with
  | match_Kstop cenv _ =>
      exact ⟨.Kstop, .refl _, trivial, .match_Kstop cenv []⟩
  | match_Kseq => contradiction
  | match_Kseq2 => contradiction
  | match_Kblock => contradiction
  | match_Kblock2 hinner ih =>
      obtain ⟨tk', hsteps, hcall', hmatch⟩ := ih hcall
      refine ⟨tk', .step (.step_skip_block _ _ _ _ _) hsteps ?_, hcall', hmatch⟩
      rfl
  | match_Kcall htrans hinner _ =>
      refine ⟨_, .refl _, ?_, .match_Kcall htrans hinner⟩
      trivial

/-! ## Properties of switch compilation -/

omit TRANSL in
/-- `Cminorgenproof.lbl_stmt_tail`. -/
inductive lbl_stmt_tail : Csharpminor.LblStmt → Nat → Csharpminor.LblStmt → Prop where
  | lstail_O (sl : Csharpminor.LblStmt) : lbl_stmt_tail sl 0 sl
  | lstail_S {c : Option Int} {s : Csharpminor.Stmt}
      {sl : Csharpminor.LblStmt} {n : Nat} {sl' : Csharpminor.LblStmt}
      (htail : lbl_stmt_tail sl n sl') :
      lbl_stmt_tail (.LScons c s sl) (n + 1) sl'

omit TRANSL [ExternalCalls] in
/-- `Cminorgenproof.switch_table_default`. -/
theorem switch_table_default (sl : Csharpminor.LblStmt) (base : Nat) :
    ∃ n, lbl_stmt_tail sl n (Csharpminor.select_switch_default sl) ∧
      (switch_table sl base).2 = n + base := by
  cases sl with
  | LSnil =>
      exact ⟨0, .lstail_O _, by simp [switch_table]⟩
  | LScons label stmt tail =>
      cases label with
      | none =>
          exact ⟨0, .lstail_O _, by simp [switch_table]⟩
      | some key =>
          obtain ⟨n, htail, hdefault⟩ := switch_table_default tail (base + 1)
          refine ⟨n + 1, .lstail_S htail, ?_⟩
          simp only [switch_table]
          rw [hdefault]
          omega

omit TRANSL [ExternalCalls] in
/-- `Cminorgenproof.switch_table_case`. -/
theorem switch_table_case (i : Int) (sl : Csharpminor.LblStmt)
    (base dfl : Nat) :
    match Csharpminor.select_switch_case i sl with
    | none => switch_target i dfl (switch_table sl base).1 = dfl
    | some sl' => ∃ n, lbl_stmt_tail sl n sl' ∧
        switch_target i dfl (switch_table sl base).1 = n + base := by
  cases sl with
  | LSnil => simp [Csharpminor.select_switch_case, switch_table, switch_target]
  | LScons label stmt tail =>
      cases label with
      | none =>
          have htail := switch_table_case i tail (base + 1) dfl
          simp only [Csharpminor.select_switch_case, switch_table]
          cases hselected : Csharpminor.select_switch_case i tail with
          | none =>
              rw [hselected] at htail
              exact htail
          | some selected =>
              rw [hselected] at htail
              obtain ⟨n, hn, heq⟩ := htail
              refine ⟨n + 1, .lstail_S hn, ?_⟩
              rw [heq]
              omega
      | some key =>
          by_cases heq : key = i
          · subst key
            simp [Csharpminor.select_switch_case, switch_table, switch_target]
            exact .lstail_O _
          · have htail := switch_table_case i tail (base + 1) dfl
            have hne : i ≠ key := Ne.symm heq
            simp only [Csharpminor.select_switch_case, switch_table, if_neg heq,
              switch_target, if_neg hne]
            cases hselected : Csharpminor.select_switch_case i tail with
            | none =>
                rw [hselected] at htail
                exact htail
            | some selected =>
                rw [hselected] at htail
                obtain ⟨n, hn, htarget⟩ := htail
                refine ⟨n + 1, .lstail_S hn, ?_⟩
                rw [htarget]
                omega

omit TRANSL [ExternalCalls] in
/-- `Cminorgenproof.switch_table_select`. -/
theorem switch_table_select (i : Int) (sl : Csharpminor.LblStmt) :
    lbl_stmt_tail sl
      (switch_target i (switch_table sl 0).2 (switch_table sl 0).1)
      (Csharpminor.select_switch i sl) := by
  unfold Csharpminor.select_switch
  have hcase := switch_table_case i sl 0 (switch_table sl 0).2
  split
  next selected hselected =>
    rw [hselected] at hcase
    obtain ⟨n, htail, htarget⟩ := hcase
    simpa using htarget ▸ htail
  next hnone =>
    rw [hnone] at hcase
    obtain ⟨n, htail, hdefault⟩ := switch_table_default sl 0
    have htarget : switch_target i (switch_table sl 0).2
        (switch_table sl 0).1 = n := by
      rw [hcase, hdefault]
      omega
    simpa using htarget ▸ htail

omit TRANSL [ExternalCalls] in
/-- `Cminorgenproof.transl_lblstmt_cont`. -/
inductive transl_lblstmt_cont (cenv : compilenv) (xenv : exit_env) :
    Csharpminor.LblStmt → Cminor.Cont → Cminor.Cont → Prop where
  | tlsc_default (k : Cminor.Cont) :
      transl_lblstmt_cont cenv xenv .LSnil k (.Kblock (.Kseq .Sskip k))
  | tlsc_case {i : Option Int} {s : Csharpminor.Stmt}
      {ls : Csharpminor.LblStmt} {k : Cminor.Cont} {ts : Cminor.Stmt}
      {k' : Cminor.Cont}
      (htrans : transl_stmt cenv (switch_env (.LScons i s ls) xenv) s = .ok ts)
      (hcont : transl_lblstmt_cont cenv xenv ls k k') :
      transl_lblstmt_cont cenv xenv (.LScons i s ls) k
        (.Kblock (.Kseq ts k'))

omit TRANSL in
/-- `Cminorgenproof.switch_descent`. -/
theorem switch_descent {cenv : compilenv} {xenv : exit_env}
    {k : Cminor.Cont} {ls : Csharpminor.LblStmt} {body s : Cminor.Stmt}
    (htrans : transl_lblstmt cenv (switch_env ls xenv) ls body = .ok s) :
    ∃ k', transl_lblstmt_cont cenv xenv ls k k' ∧
      ∀ fn sp e m, Smallstep.Plus Cminor.Step (tge tprog)
        (Cminor.State.State fn s k sp e m) E0
        (Cminor.State.State fn body k' sp e m) := by
  cases ls with
  | LSnil =>
      simp only [transl_lblstmt] at htrans
      cases htrans
      refine ⟨.Kblock (.Kseq .Sskip k), .tlsc_default k, ?_⟩
      intro fn sp e m
      exact Smallstep.plus_two Cminor.Step
        (.step_seq fn (.Sblock body) .Sskip k sp e m)
        (.step_block fn body (.Kseq .Sskip k) sp e m) rfl
  | LScons i stmt tail =>
      simp only [switch_env, transl_lblstmt] at htrans
      obtain ⟨tstmt, hstmt, htail⟩ := Res.bind_inversion htrans
      obtain ⟨k', hcont, hsteps⟩ :=
        switch_descent (k := k) htail
      refine ⟨.Kblock (.Kseq tstmt k'), .tlsc_case hstmt hcont, ?_⟩
      intro fn sp e m
      exact Smallstep.plus_star_trans Cminor.Step (hsteps fn sp e m)
        (Smallstep.star_two Cminor.Step
          (.step_seq fn (.Sblock body) tstmt k' sp e m)
          (.step_block fn body (.Kseq tstmt k') sp e m) rfl) rfl

omit TRANSL in
/-- `Cminorgenproof.switch_ascent`. -/
theorem switch_ascent {fn : Cminor.Function} {sp : Val} {e : Cminor.env}
    {m : Mem} {cenv : compilenv} {xenv : exit_env}
    {ls : Csharpminor.LblStmt} {n : Nat} {ls' : Csharpminor.LblStmt}
    (htail : lbl_stmt_tail ls n ls') {k k₁ : Cminor.Cont}
    (hcont : transl_lblstmt_cont cenv xenv ls k k₁) :
    ∃ k₂, Smallstep.Star Cminor.Step (tge tprog)
        (Cminor.State.State fn (.Sexit n) k₁ sp e m) E0
        (Cminor.State.State fn (.Sexit 0) k₂ sp e m) ∧
      transl_lblstmt_cont cenv xenv ls' k k₂ := by
  induction htail generalizing k₁ with
  | lstail_O => exact ⟨k₁, .refl _, hcont⟩
  | lstail_S htail ih =>
      cases hcont with
      | tlsc_case hstmt hinner =>
          obtain ⟨k₂, hsteps, hcont'⟩ := ih hinner
          refine ⟨k₂,
            .step (.step_exit_block_succ fn _ _ sp e m)
              (.step (.step_exit_seq fn _ _ _ sp e m) hsteps rfl) rfl,
            hcont'⟩

omit TRANSL [ExternalCalls] in
/-- `Cminorgenproof.switch_match_cont`. -/
theorem switch_match_cont {cenv : compilenv} {xenv : exit_env}
    {k : Csharpminor.Cont} {cs : callstack} {tk : Cminor.Cont}
    {ls : Csharpminor.LblStmt} {tk' : Cminor.Cont}
    (hmatch : match_cont k tk cenv xenv cs)
    (hcont : transl_lblstmt_cont cenv xenv ls tk tk') :
    match_cont (.Kseq (Csharpminor.seq_of_lbl_stmt ls) k) tk' cenv
      (false :: switch_env ls xenv) cs := by
  cases ls with
  | LSnil =>
      cases hcont
      exact .match_Kblock2 (.match_Kseq rfl hmatch)
  | LScons i stmt tail =>
      cases hcont with
      | tlsc_case hstmt hinner =>
          exact .match_Kblock2 (.match_Kseq2 hstmt
            (switch_match_cont hmatch hinner))

omit TRANSL in
/-- `Cminorgenproof.switch_match_states`. -/
theorem switch_match_states {fn : Csharpminor.Function}
    {k : Csharpminor.Cont} {e : Csharpminor.env}
    {le : Csharpminor.temp_env} {m : Mem} {tfn : Cminor.Function}
    {ts : Cminor.Stmt} {tk : Cminor.Cont} {sp : Block} {te : Cminor.env}
    {tm : Mem} {cenv : compilenv} {xenv : exit_env} {f : Meminj}
    {lo hi : Block} {cs : callstack} {sz : Int}
    {ls : Csharpminor.LblStmt} {body : Cminor.Stmt} {tk' : Cminor.Cont}
    (htransFn : transl_funbody cenv sz fn = .ok tfn)
    (htrans : transl_lblstmt cenv (switch_env ls xenv) ls body = .ok ts)
    (hinj : Mem.inject f m tm)
    (hstack : match_callstack prog f m tm
      (.Frame cenv tfn e le te sp lo hi :: cs) m.nextblock tm.nextblock)
    (hmatch : match_cont k tk cenv xenv cs)
    (hcont : transl_lblstmt_cont cenv xenv ls tk tk') :
    ∃ state, Smallstep.Plus Cminor.Step (tge tprog)
        (Cminor.State.State tfn (.Sexit 0) tk' (.Vptr sp POfs.zero) te tm)
        E0 state ∧
      match_states prog
        (Csharpminor.State.State fn (Csharpminor.seq_of_lbl_stmt ls) k e le m)
        state := by
  cases hcont with
  | tlsc_default tk =>
      simp only [transl_lblstmt] at htrans
      cases htrans
      refine ⟨_, Smallstep.plus_two Cminor.Step
        (.step_exit_block_0 tfn (.Kseq .Sskip tk) (.Vptr sp POfs.zero) te tm)
        (.step_skip_seq tfn .Sskip tk (.Vptr sp POfs.zero) te tm) rfl, ?_⟩
      exact .match_state htransFn rfl hinj hstack hmatch
  | tlsc_case hstmt hinner =>
      refine ⟨_, Smallstep.plus_two Cminor.Step
        (.step_exit_block_0 tfn _ (.Vptr sp POfs.zero) te tm)
        (.step_skip_seq tfn _ _ (.Vptr sp POfs.zero) te tm) rfl, ?_⟩
      exact .match_state_seq htransFn hstmt hinj hstack
        (switch_match_cont hmatch hinner)

omit TRANSL [ExternalCalls] in
/-- `Cminorgenproof.transl_lblstmt_suffix`. -/
theorem transl_lblstmt_suffix {cenv : compilenv} {xenv : exit_env}
    {ls : Csharpminor.LblStmt} {n : Nat} {ls' : Csharpminor.LblStmt}
    (htail : lbl_stmt_tail ls n ls') {body ts : Cminor.Stmt}
    (htrans : transl_lblstmt cenv (switch_env ls xenv) ls body = .ok ts) :
    ∃ body' ts', transl_lblstmt cenv (switch_env ls' xenv) ls' body' = .ok ts' := by
  induction htail generalizing body ts with
  | lstail_O => exact ⟨body, ts, htrans⟩
  | lstail_S htail ih =>
      simp only [transl_lblstmt] at htrans
      obtain ⟨tstmt, _, htailTrans⟩ := Res.bind_inversion htrans
      exact ih htailTrans

/-! ## Commutation between label lookup and compilation -/

omit TRANSL [ExternalCalls] in
/-- `Cminorgenproof.transl_lblstmt_find_label_context`. -/
theorem transl_lblstmt_find_label_context {lbl : Csharpminor.Label}
    {cenv : compilenv} {xenv : exit_env} {ls : Csharpminor.LblStmt}
    {body ts : Cminor.Stmt} {tk₁ tk₂ : Cminor.Cont}
    {ts' : Cminor.Stmt} {tk' : Cminor.Cont}
    (htrans : transl_lblstmt cenv (switch_env ls xenv) ls body = .ok ts)
    (hcont : transl_lblstmt_cont cenv xenv ls tk₁ tk₂)
    (hfind : Cminor.find_label lbl body tk₂ = some (ts', tk')) :
    Cminor.find_label lbl ts tk₁ = some (ts', tk') := by
  cases ls with
  | LSnil =>
      cases hcont
      simp only [transl_lblstmt] at htrans
      cases htrans
      simp only [Cminor.find_label]
      rw [hfind]
  | LScons label stmt tail =>
      cases hcont with
      | tlsc_case hstmt hinner =>
          simp only [switch_env, transl_lblstmt] at htrans
          obtain ⟨tstmt, hstmt', htail⟩ := Res.bind_inversion htrans
          simp only [switch_env] at hstmt
          rw [hstmt] at hstmt'
          cases hstmt'
          apply transl_lblstmt_find_label_context htail hinner
          simp only [Cminor.find_label]
          rw [hfind]

omit TRANSL [ExternalCalls] in
/-- A constructive projection of the continuation component of
`switch_descent`, used where no operational-semantics instance is needed. -/
private theorem transl_lblstmt_cont_exists {cenv : compilenv}
    {xenv : exit_env} {ls : Csharpminor.LblStmt} {body ts : Cminor.Stmt}
    {k : Cminor.Cont}
    (htrans : transl_lblstmt cenv (switch_env ls xenv) ls body = .ok ts) :
    ∃ k', transl_lblstmt_cont cenv xenv ls k k' := by
  cases ls with
  | LSnil =>
      simp only [transl_lblstmt] at htrans
      cases htrans
      exact ⟨_, .tlsc_default k⟩
  | LScons label stmt tail =>
      simp only [switch_env, transl_lblstmt] at htrans
      obtain ⟨tstmt, hstmt, htail⟩ := Res.bind_inversion htrans
      obtain ⟨k', hcont⟩ := transl_lblstmt_cont_exists (k := k) htail
      exact ⟨.Kblock (.Kseq tstmt k'), .tlsc_case hstmt hcont⟩

omit TRANSL [ExternalCalls] in
mutual
  /-- `Cminorgenproof.transl_find_label`. -/
  theorem transl_find_label (lbl : Csharpminor.Label) (cenv : compilenv)
      (cs : callstack) {s : Csharpminor.Stmt} {k : Csharpminor.Cont}
      {xenv : exit_env} {ts : Cminor.Stmt} {tk : Cminor.Cont}
      (htrans : transl_stmt cenv xenv s = .ok ts)
      (hcont : match_cont k tk cenv xenv cs) :
      match Csharpminor.find_label lbl s k with
      | none => Cminor.find_label lbl ts tk = none
      | some (s', k') =>
          ∃ ts' tk' xenv', Cminor.find_label lbl ts tk = some (ts', tk') ∧
            transl_stmt cenv xenv' s' = .ok ts' ∧
            match_cont k' tk' cenv xenv' cs := by
    cases s with
    | Sskip =>
        cases htrans
        rfl
    | Sset id rhs =>
        simp only [transl_stmt] at htrans
        obtain ⟨trhs, _, hret⟩ := Res.bind_inversion htrans
        cases hret
        rfl
    | Sstore chunk addr rhs =>
        simp only [transl_stmt] at htrans
        obtain ⟨taddr, _, hrest⟩ := Res.bind_inversion htrans
        obtain ⟨trhs, _, hret⟩ := Res.bind_inversion hrest
        cases hret
        rfl
    | Scall dst sg fn args =>
        simp only [transl_stmt] at htrans
        obtain ⟨tfn, _, hrest⟩ := Res.bind_inversion htrans
        obtain ⟨targs, _, hret⟩ := Res.bind_inversion hrest
        cases hret
        rfl
    | Sbuiltin dst ef args =>
        simp only [transl_stmt] at htrans
        obtain ⟨targs, _, hret⟩ := Res.bind_inversion htrans
        cases hret
        rfl
    | Sseq first second =>
        simp only [transl_stmt] at htrans
        obtain ⟨tfirst, hfirstTrans, hrest⟩ := Res.bind_inversion htrans
        obtain ⟨tsecond, hsecondTrans, hret⟩ := Res.bind_inversion hrest
        cases hret
        have hfirst := transl_find_label lbl cenv cs hfirstTrans
          (match_cont.match_Kseq hsecondTrans hcont)
        cases hsrc : Csharpminor.find_label lbl first (.Kseq second k) with
        | none =>
            rw [hsrc] at hfirst
            have hsecond := transl_find_label lbl cenv cs hsecondTrans hcont
            simpa only [Csharpminor.find_label, hsrc, Cminor.find_label,
              hfirst] using hsecond
        | some result =>
            rcases result with ⟨s', k'⟩
            rw [hsrc] at hfirst
            obtain ⟨ts', tk', xenv', hfind, hstmt, hmatch⟩ := hfirst
            simp only [Csharpminor.find_label, hsrc]
            refine ⟨ts', tk', xenv', ?_, hstmt, hmatch⟩
            simp only [Cminor.find_label]
            rw [hfind]
    | Sifthenelse cond ifso ifnot =>
        simp only [transl_stmt] at htrans
        obtain ⟨tcond, _, hrest⟩ := Res.bind_inversion htrans
        obtain ⟨tifso, hifsoTrans, hrest⟩ := Res.bind_inversion hrest
        obtain ⟨tifnot, hifnotTrans, hret⟩ := Res.bind_inversion hrest
        cases hret
        have hifso := transl_find_label lbl cenv cs hifsoTrans hcont
        cases hsrc : Csharpminor.find_label lbl ifso k with
        | none =>
            rw [hsrc] at hifso
            have hifnot := transl_find_label lbl cenv cs hifnotTrans hcont
            simpa only [Csharpminor.find_label, hsrc, Cminor.find_label,
              hifso] using hifnot
        | some result =>
            rcases result with ⟨s', k'⟩
            rw [hsrc] at hifso
            obtain ⟨ts', tk', xenv', hfind, hstmt, hmatch⟩ := hifso
            simp only [Csharpminor.find_label, hsrc]
            refine ⟨ts', tk', xenv', ?_, hstmt, hmatch⟩
            simp only [Cminor.find_label]
            rw [hfind]
    | Sloop body =>
        simp only [transl_stmt] at htrans
        obtain ⟨tbody, hbodyTrans, hret⟩ := Res.bind_inversion htrans
        cases hret
        have hloop : transl_stmt cenv xenv (.Sloop body) = .ok (.Sloop tbody) := by
          simp only [transl_stmt, hbodyTrans, Res.bind_def, Res.bind]
          rfl
        simpa only [Csharpminor.find_label, Cminor.find_label] using
          transl_find_label lbl cenv cs hbodyTrans
            (match_cont.match_Kseq hloop hcont)
    | Sblock body =>
        simp only [transl_stmt] at htrans
        obtain ⟨tbody, hbodyTrans, hret⟩ := Res.bind_inversion htrans
        cases hret
        simpa only [Csharpminor.find_label, Cminor.find_label] using
          transl_find_label lbl cenv cs hbodyTrans
            (match_cont.match_Kblock hcont)
    | Sexit depth =>
        cases htrans
        rfl
    | Sswitch isLong arg cases =>
        cases htable : switch_table cases 0 with
        | mk table default =>
            simp only [transl_stmt, htable] at htrans
            obtain ⟨targ, _, hlabels⟩ := Res.bind_inversion htrans
            obtain ⟨tk₁, hlabelsCont⟩ :=
              transl_lblstmt_cont_exists (k := tk) hlabels
            exact transl_lblstmt_find_label lbl cenv cs hlabels hcont
              hlabelsCont rfl
    | Sreturn result =>
        cases result with
        | none =>
            cases htrans
            rfl
        | some value =>
            simp only [transl_stmt] at htrans
            obtain ⟨tvalue, _, hret⟩ := Res.bind_inversion htrans
            cases hret
            rfl
    | Slabel label body =>
        simp only [transl_stmt] at htrans
        obtain ⟨tbody, hbodyTrans, hret⟩ := Res.bind_inversion htrans
        cases hret
        by_cases heq : lbl = label
        · simp only [Csharpminor.find_label, Cminor.find_label, if_pos heq]
          exact ⟨tbody, tk, xenv, rfl, hbodyTrans, hcont⟩
        · simpa only [Csharpminor.find_label, Cminor.find_label,
            if_neg heq] using transl_find_label lbl cenv cs hbodyTrans hcont
    | Sgoto label =>
        cases htrans
        rfl

  /-- `Cminorgenproof.transl_lblstmt_find_label`. -/
  theorem transl_lblstmt_find_label (lbl : Csharpminor.Label)
      (cenv : compilenv) (cs : callstack) {ls : Csharpminor.LblStmt}
      {xenv : exit_env} {body : Cminor.Stmt} {k : Csharpminor.Cont}
      {ts : Cminor.Stmt} {tk tk₁ : Cminor.Cont}
      (htrans : transl_lblstmt cenv (switch_env ls xenv) ls body = .ok ts)
      (hmatch : match_cont k tk cenv xenv cs)
      (hcont : transl_lblstmt_cont cenv xenv ls tk tk₁)
      (hbody : Cminor.find_label lbl body tk₁ = none) :
      match Csharpminor.find_label_ls lbl ls k with
      | none => Cminor.find_label lbl ts tk = none
      | some (s', k') =>
          ∃ ts' tk' xenv', Cminor.find_label lbl ts tk = some (ts', tk') ∧
            transl_stmt cenv xenv' s' = .ok ts' ∧
            match_cont k' tk' cenv xenv' cs := by
    cases ls with
    | LSnil =>
        cases hcont
        simp only [transl_lblstmt] at htrans
        cases htrans
        simp only [Csharpminor.find_label_ls, Cminor.find_label]
        rw [hbody]
    | LScons label stmt tail =>
        cases hcont with
        | tlsc_case hstmt hinner =>
            simp only [switch_env, transl_lblstmt] at htrans
            obtain ⟨tstmt, hstmt', htail⟩ := Res.bind_inversion htrans
            simp only [switch_env] at hstmt
            rw [hstmt] at hstmt'
            cases hstmt'
            have hstmtFind := transl_find_label lbl cenv cs hstmt
              (switch_match_cont hmatch hinner)
            cases hsrc : Csharpminor.find_label lbl stmt
                (.Kseq (Csharpminor.seq_of_lbl_stmt tail) k) with
            | some result =>
                rcases result with ⟨s', k'⟩
                rw [hsrc] at hstmtFind
                obtain ⟨ts', tk', xenv', hfind, hstmtTrans, hmatch'⟩ := hstmtFind
                simp only [Csharpminor.find_label_ls, hsrc]
                refine ⟨ts', tk', xenv', ?_, hstmtTrans, hmatch'⟩
                apply transl_lblstmt_find_label_context htail hinner
                simp only [Cminor.find_label]
                rw [hbody, hfind]
            | none =>
                rw [hsrc] at hstmtFind
                simp only at hstmtFind
                simp only [Csharpminor.find_label_ls, hsrc]
                apply transl_lblstmt_find_label lbl cenv cs htail hmatch hinner
                simp only [Cminor.find_label]
                rw [hbody, hstmtFind]
end

omit TRANSL [ExternalCalls] in
/-- `Cminorgenproof.transl_find_label_body`. -/
theorem transl_find_label_body {cenv : compilenv} {xenv : exit_env}
    {size : Int} {fn : Csharpminor.Function} {tfn : Cminor.Function}
    {k : Csharpminor.Cont} {tk : Cminor.Cont} {cs : callstack}
    {lbl : Csharpminor.Label} {s' : Csharpminor.Stmt} {k' : Csharpminor.Cont}
    (htrans : transl_funbody cenv size fn = .ok tfn)
    (hcont : match_cont k tk cenv xenv cs)
    (hfind : Csharpminor.find_label lbl fn.fn_body
      (Csharpminor.call_cont k) = some (s', k')) :
    ∃ ts' tk' xenv',
      Cminor.find_label lbl tfn.fn_body (Cminor.call_cont tk) = some (ts', tk') ∧
      transl_stmt cenv xenv' s' = .ok ts' ∧
      match_cont k' tk' cenv xenv' cs := by
  unfold transl_funbody at htrans
  obtain ⟨tbody, hbody, hret⟩ := Res.bind_inversion htrans
  cases hret
  have hresult := transl_find_label lbl cenv cs hbody (match_call_cont hcont)
  rw [hfind] at hresult
  exact hresult

omit TRANSL [ExternalCalls] in
/-- `Cminorgenproof.seq_left_depth`. -/
def seq_left_depth : Csharpminor.Stmt → Nat
  | .Sseq first _ => seq_left_depth first + 1
  | _ => 0

omit TRANSL [ExternalCalls] in
/-- `Cminorgenproof.measure`. -/
def measure : Csharpminor.State → Nat
  | .State _ stmt _ _ _ _ => seq_left_depth stmt
  | _ => 0

omit TRANSL in
/-- Normalize target-only continuation blocks after a source `skip/seq` step. -/
private theorem simulate_skip_seq {fn : Csharpminor.Function}
    {s : Csharpminor.Stmt} {k : Csharpminor.Cont} {e : Csharpminor.env}
    {le : Csharpminor.temp_env} {m : Mem} {tfn : Cminor.Function}
    {tk : Cminor.Cont} {sp : Block} {te : Cminor.env} {tm : Mem}
    {cenv : compilenv} {xenv : exit_env} {f : Meminj} {lo hi : Block}
    {cs : callstack} {sz : Int}
    (htransFn : transl_funbody cenv sz fn = .ok tfn)
    (hinj : Mem.inject f m tm)
    (hstack : match_callstack prog f m tm
      (.Frame cenv tfn e le te sp lo hi :: cs) m.nextblock tm.nextblock)
    (hcont : match_cont (.Kseq s k) tk cenv xenv cs) :
    ∃ state, Smallstep.Plus Cminor.Step (tge tprog)
        (Cminor.State.State tfn .Sskip tk (.Vptr sp POfs.zero) te tm)
        E0 state ∧
      match_states prog (Csharpminor.State.State fn s k e le m) state := by
  generalize hsource : Csharpminor.Cont.Kseq s k = source at hcont
  induction hcont generalizing s k with
  | match_Kseq hstmt hinner _ =>
      cases hsource
      refine ⟨_, Smallstep.plus_one Cminor.Step
        (.step_skip_seq tfn _ _ (.Vptr sp POfs.zero) te tm), ?_⟩
      exact .match_state htransFn hstmt hinj hstack hinner
  | match_Kseq2 hstmt hinner _ =>
      cases hsource
      refine ⟨_, Smallstep.plus_one Cminor.Step
        (.step_skip_seq tfn _ _ (.Vptr sp POfs.zero) te tm), ?_⟩
      exact .match_state_seq htransFn hstmt hinj hstack hinner
  | match_Kblock2 hinner ih =>
      obtain ⟨state, hsteps, hmatch⟩ := ih htransFn hstack hsource
      exact ⟨state, Smallstep.plus_left' Cminor.Step
        (.step_skip_block tfn _ (.Vptr sp POfs.zero) te tm) hsteps rfl,
        hmatch⟩
  | match_Kstop => cases hsource
  | match_Kblock => cases hsource
  | match_Kcall => cases hsource

omit TRANSL in
/-- Normalize target-only continuation blocks after a source `skip/block` step. -/
private theorem simulate_skip_block {fn : Csharpminor.Function}
    {k : Csharpminor.Cont} {e : Csharpminor.env}
    {le : Csharpminor.temp_env} {m : Mem} {tfn : Cminor.Function}
    {tk : Cminor.Cont} {sp : Block} {te : Cminor.env} {tm : Mem}
    {cenv : compilenv} {xenv : exit_env} {f : Meminj} {lo hi : Block}
    {cs : callstack} {sz : Int}
    (htransFn : transl_funbody cenv sz fn = .ok tfn)
    (hinj : Mem.inject f m tm)
    (hstack : match_callstack prog f m tm
      (.Frame cenv tfn e le te sp lo hi :: cs) m.nextblock tm.nextblock)
    (hcont : match_cont (.Kblock k) tk cenv xenv cs) :
    ∃ state, Smallstep.Plus Cminor.Step (tge tprog)
        (Cminor.State.State tfn .Sskip tk (.Vptr sp POfs.zero) te tm)
        E0 state ∧
      match_states prog (Csharpminor.State.State fn .Sskip k e le m) state := by
  generalize hsource : Csharpminor.Cont.Kblock k = source at hcont
  induction hcont generalizing k with
  | match_Kblock hinner _ =>
      cases hsource
      refine ⟨_, Smallstep.plus_one Cminor.Step
        (.step_skip_block tfn _ (.Vptr sp POfs.zero) te tm), ?_⟩
      exact .match_state htransFn rfl hinj hstack hinner
  | match_Kblock2 hinner ih =>
      obtain ⟨state, hsteps, hmatch⟩ := ih htransFn hstack hsource
      exact ⟨state, Smallstep.plus_left' Cminor.Step
        (.step_skip_block tfn _ (.Vptr sp POfs.zero) te tm) hsteps rfl,
        hmatch⟩
  | match_Kstop => cases hsource
  | match_Kseq => cases hsource
  | match_Kseq2 => cases hsource
  | match_Kcall => cases hsource

omit TRANSL in
/-- Normalize target continuations after a source exit crosses a sequence. -/
private theorem simulate_exit_seq {fn : Csharpminor.Function}
    {depth : Nat} {s : Csharpminor.Stmt} {k : Csharpminor.Cont}
    {e : Csharpminor.env} {le : Csharpminor.temp_env} {m : Mem}
    {tfn : Cminor.Function} {tk : Cminor.Cont} {sp : Block}
    {te : Cminor.env} {tm : Mem} {cenv : compilenv} {xenv : exit_env}
    {f : Meminj} {lo hi : Block} {cs : callstack} {sz : Int}
    (htransFn : transl_funbody cenv sz fn = .ok tfn)
    (hinj : Mem.inject f m tm)
    (hstack : match_callstack prog f m tm
      (.Frame cenv tfn e le te sp lo hi :: cs) m.nextblock tm.nextblock)
    (hcont : match_cont (.Kseq s k) tk cenv xenv cs) :
    ∃ state, Smallstep.Plus Cminor.Step (tge tprog)
        (Cminor.State.State tfn (.Sexit (shift_exit xenv depth)) tk
          (.Vptr sp POfs.zero) te tm) E0 state ∧
      match_states prog
        (Csharpminor.State.State fn (.Sexit depth) k e le m) state := by
  generalize hsource : Csharpminor.Cont.Kseq s k = source at hcont
  induction hcont generalizing depth s k with
  | match_Kseq hstmt hinner _ =>
      cases hsource
      refine ⟨_, Smallstep.plus_one Cminor.Step
        (.step_exit_seq tfn _ _ _ (.Vptr sp POfs.zero) te tm), ?_⟩
      exact .match_state htransFn rfl hinj hstack hinner
  | match_Kseq2 hstmt hinner ih =>
      cases hsource
      obtain ⟨state, hsteps, hmatch⟩ := ih htransFn hstack rfl
      exact ⟨state, Smallstep.plus_left' Cminor.Step
        (.step_exit_seq tfn _ _ _ (.Vptr sp POfs.zero) te tm) hsteps rfl,
        hmatch⟩
  | match_Kblock2 hinner ih =>
      obtain ⟨state, hsteps, hmatch⟩ := ih htransFn hstack hsource
      exact ⟨state, Smallstep.plus_left' Cminor.Step
        (.step_exit_block_succ tfn _ _ (.Vptr sp POfs.zero) te tm)
        hsteps rfl, hmatch⟩
  | match_Kstop => cases hsource
  | match_Kblock => cases hsource
  | match_Kcall => cases hsource

omit TRANSL in
/-- Normalize target continuations after a zero exit crosses a block. -/
private theorem simulate_exit_block_zero {fn : Csharpminor.Function}
    {k : Csharpminor.Cont} {e : Csharpminor.env}
    {le : Csharpminor.temp_env} {m : Mem} {tfn : Cminor.Function}
    {tk : Cminor.Cont} {sp : Block} {te : Cminor.env} {tm : Mem}
    {cenv : compilenv} {xenv : exit_env} {f : Meminj} {lo hi : Block}
    {cs : callstack} {sz : Int}
    (htransFn : transl_funbody cenv sz fn = .ok tfn)
    (hinj : Mem.inject f m tm)
    (hstack : match_callstack prog f m tm
      (.Frame cenv tfn e le te sp lo hi :: cs) m.nextblock tm.nextblock)
    (hcont : match_cont (.Kblock k) tk cenv xenv cs) :
    ∃ state, Smallstep.Plus Cminor.Step (tge tprog)
        (Cminor.State.State tfn (.Sexit (shift_exit xenv 0)) tk
          (.Vptr sp POfs.zero) te tm) E0 state ∧
      match_states prog
        (Csharpminor.State.State fn .Sskip k e le m) state := by
  generalize hsource : Csharpminor.Cont.Kblock k = source at hcont
  induction hcont generalizing k with
  | match_Kblock hinner _ =>
      cases hsource
      refine ⟨_, Smallstep.plus_one Cminor.Step
        (.step_exit_block_0 tfn _ (.Vptr sp POfs.zero) te tm), ?_⟩
      exact .match_state htransFn rfl hinj hstack hinner
  | match_Kblock2 hinner ih =>
      obtain ⟨state, hsteps, hmatch⟩ := ih htransFn hstack hsource
      exact ⟨state, Smallstep.plus_left' Cminor.Step
        (.step_exit_block_succ tfn _ _ (.Vptr sp POfs.zero) te tm)
        hsteps rfl, hmatch⟩
  | match_Kstop => cases hsource
  | match_Kseq => cases hsource
  | match_Kseq2 => cases hsource
  | match_Kcall => cases hsource

omit TRANSL in
/-- Normalize target continuations after a positive exit crosses a block. -/
private theorem simulate_exit_block_succ {fn : Csharpminor.Function}
    {depth : Nat} {k : Csharpminor.Cont} {e : Csharpminor.env}
    {le : Csharpminor.temp_env} {m : Mem} {tfn : Cminor.Function}
    {tk : Cminor.Cont} {sp : Block} {te : Cminor.env} {tm : Mem}
    {cenv : compilenv} {xenv : exit_env} {f : Meminj} {lo hi : Block}
    {cs : callstack} {sz : Int}
    (htransFn : transl_funbody cenv sz fn = .ok tfn)
    (hinj : Mem.inject f m tm)
    (hstack : match_callstack prog f m tm
      (.Frame cenv tfn e le te sp lo hi :: cs) m.nextblock tm.nextblock)
    (hcont : match_cont (.Kblock k) tk cenv xenv cs) :
    ∃ state, Smallstep.Plus Cminor.Step (tge tprog)
        (Cminor.State.State tfn (.Sexit (shift_exit xenv (depth + 1))) tk
          (.Vptr sp POfs.zero) te tm) E0 state ∧
      match_states prog
        (Csharpminor.State.State fn (.Sexit depth) k e le m) state := by
  generalize hsource : Csharpminor.Cont.Kblock k = source at hcont
  induction hcont generalizing depth k with
  | match_Kblock hinner _ =>
      cases hsource
      refine ⟨_, Smallstep.plus_one Cminor.Step
        (.step_exit_block_succ tfn _ _ (.Vptr sp POfs.zero) te tm), ?_⟩
      exact .match_state htransFn rfl hinj hstack hinner
  | match_Kblock2 hinner ih =>
      obtain ⟨state, hsteps, hmatch⟩ := ih htransFn hstack hsource
      exact ⟨state, Smallstep.plus_left' Cminor.Step
        (.step_exit_block_succ tfn _ _ (.Vptr sp POfs.zero) te tm)
        hsteps rfl, hmatch⟩
  | match_Kstop => cases hsource
  | match_Kseq => cases hsource
  | match_Kseq2 => cases hsource
  | match_Kcall => cases hsource

/-- `Cminorgenproof.transl_step_correct`. -/
theorem transl_step_correct {source₁ : Csharpminor.State} {trace : Trace}
    {source₂ : Csharpminor.State}
    (hstep : Csharpminor.Step (ge prog) source₁ trace source₂)
    {target₁ : Cminor.State} (hmatch : match_states prog source₁ target₁) :
    (∃ target₂, Smallstep.Plus Cminor.Step (tge tprog)
        target₁ trace target₂ ∧ match_states prog source₂ target₂) ∨
      (measure source₂ < measure source₁ ∧ trace = E0 ∧
        match_states prog source₂ target₁) := by
  cases hstep <;> cases hmatch
  case step_skip_seq.match_state =>
    rename_i fn s k e le m tfn ts tk sp te tm cenv xenv f lo hi cs sz
      htransFn htrans hcont hinj hstack
    cases htrans
    left
    exact simulate_skip_seq prog tprog htransFn hinj hstack hcont
  case step_skip_block.match_state =>
    rename_i fn k e le m tfn ts tk sp te tm cenv xenv f lo hi cs sz
      htransFn htrans hcont hinj hstack
    cases htrans
    left
    exact simulate_skip_block prog tprog htransFn hinj hstack hcont
  case step_skip_call.match_state =>
    rename_i fn k e le m m' hcall hfree tfn ts tk sp te tm cenv xenv f
      lo hi cs sz htransFn htrans hcont hinj hstack
    cases htrans
    obtain ⟨tk', hsteps, htargetCall, hcont'⟩ :=
      match_is_call_cont (tprog := tprog) hcont hcall
    obtain ⟨tm', hfreeTarget, hstack', hinj'⟩ :=
      match_callstack_freelist prog hinj hfree hstack
    left
    refine ⟨.Returnstate .Vundef tk' tm',
      Smallstep.plus_right Cminor.Step hsteps
        (.step_skip_call tfn tk' sp te tm tm' htargetCall hfreeTarget) rfl,
      ?_⟩
    exact .match_returnstate hinj' hstack' hcont' (.val_inject_undef _)
  case step_set.match_state =>
    rename_i fn id rhs k e le m v heval tfn ts tk sp te tm cenv xenv f
      lo hi cs sz htransFn htrans hcont hinj hstack
    simp only [transl_stmt] at htrans
    obtain ⟨trhs, hrhs, hret⟩ := Res.bind_inversion htrans
    cases hret
    obtain ⟨tv, heval', hvinj⟩ :=
      transl_expr_correct prog tprog TRANSL hinj hstack heval hrhs
    left
    refine ⟨_, Smallstep.plus_one Cminor.Step
      (.step_assign tfn id trhs tk (.Vptr sp POfs.zero) te tm tv heval'), ?_⟩
    exact .match_state htransFn rfl hinj
      (match_callstack_set_temp prog hvinj hstack) hcont
  case step_call.match_state =>
    rename_i caller dst sg fn args k e le m vf vargs fd hfn hargs hfind
      hsig tfn ts tk sp te tm cenv xenv f lo hi cs sz htransFn htrans
      hcont hinj hstack
    simp only [transl_stmt] at htrans
    obtain ⟨tfnExpr, hfnTrans, hrest⟩ := Res.bind_inversion htrans
    obtain ⟨targs, hargsTrans, hret⟩ := Res.bind_inversion hrest
    cases hret
    obtain ⟨tfd, hfindTarget, htransFd⟩ :=
      functions_translated prog tprog TRANSL hfind
    obtain ⟨tvf, hfnEval, hvfInj⟩ :=
      transl_expr_correct prog tprog TRANSL hinj hstack hfn hfnTrans
    obtain ⟨bound, hglobal⟩ := match_callstack_match_globalenvs prog hstack
    have hvfEq : tvf = vf :=
      val_inject_function_pointer prog hfind hglobal hvfInj
    subst tvf
    obtain ⟨tvargs, hargsEval, hargsInj⟩ :=
      transl_exprlist_correct prog tprog TRANSL hinj hstack hargs hargsTrans
    have hsigTarget : Cminor.funsig tfd = sg :=
      (sig_preserved htransFd).trans hsig
    left
    refine ⟨_, Smallstep.plus_one Cminor.Step
      (.step_call tfn dst sg tfnExpr targs tk (.Vptr sp POfs.zero) te tm
        vf tvargs tfd hfnEval hargsEval hfindTarget hsigTarget), ?_⟩
    exact .match_callstate htransFd hinj hstack
      (.match_Kcall (cenv' := cenv) htransFn hcont) trivial hargsInj
  case step_store.match_state =>
    rename_i fn chunk addr rhs k e le m vaddr v m' haddr hrhs hstore
      tfn ts tk sp te tm cenv xenv f lo hi cs sz htransFn htrans hcont
      hinj hstack
    simp only [transl_stmt] at htrans
    obtain ⟨taddr, haddrTrans, hrest⟩ := Res.bind_inversion htrans
    obtain ⟨trhs, hrhsTrans, hret⟩ := Res.bind_inversion hrest
    cases hret
    obtain ⟨tvaddr, haddrEval, haddrInj⟩ :=
      transl_expr_correct prog tprog TRANSL hinj hstack haddr haddrTrans
    obtain ⟨tv, hrhsEval, hvInj⟩ :=
      transl_expr_correct prog tprog TRANSL hinj hstack hrhs hrhsTrans
    obtain ⟨tm', hstoreTarget, hinj'⟩ :=
      Mem.storev_mapped_inject hinj hstore haddrInj hvInj
    cases haddrInj with
    | inject_ptr b ofs tb to delta hmap hoff =>
        have hsrcStore := Mem.storev_store chunk b ofs v m m' hstore
        have htgtStore := Mem.storev_store chunk tb to tv tm tm' hstoreTarget
        have hstack' : match_callstack prog f m' tm'
            (.Frame cenv tfn e le te sp lo hi :: cs)
            m'.nextblock tm'.nextblock := by
          rw [Mem.nextblock_store chunk m b (POfs.unsigned ofs) v m' hsrcStore,
            Mem.nextblock_store chunk tm tb (POfs.unsigned to) tv tm' htgtStore]
          apply match_callstack_invariant prog hstack (inject_incr_refl f)
          · intro block off p _ hp
            exact Mem.perm_store_2 chunk m b (POfs.unsigned ofs) v m'
              hsrcStore block off .Max p hp
          · intro block off _ hp
            exact Mem.perm_store_1 chunk tm tb (POfs.unsigned to) tv tm'
              htgtStore block off .Cur .Freeable hp
          · intro _ _
            rfl
          · intro _ _ _ hmap' _
            exact hmap'
        left
        refine ⟨_, Smallstep.plus_one Cminor.Step
          (.step_store tfn chunk taddr trhs tk (.Vptr sp POfs.zero) te tm
            (.Vptr tb to) tv tm' haddrEval hrhsEval hstoreTarget), ?_⟩
        exact .match_state htransFn rfl hinj' hstack' hcont
    | inject_int => simp [Mem.storev] at hstore
    | inject_long => simp [Mem.storev] at hstore
    | inject_float => simp [Mem.storev] at hstore
    | inject_single => simp [Mem.storev] at hstore
    | val_inject_undef => simp [Mem.storev] at hstore
  case step_builtin.match_state =>
    rename_i trace fn dst ef args k e le m vargs vres m' hargs hext tfn ts
      tk sp te tm cenv xenv f lo hi cs sz htransFn htrans hcont hinj hstack
    simp only [transl_stmt] at htrans
    obtain ⟨targs, hargsTrans, hret⟩ := Res.bind_inversion htrans
    cases hret
    obtain ⟨tvargs, hargsEval, hargsInj⟩ :=
      transl_exprlist_correct prog tprog TRANSL hinj hstack hargs hargsTrans
    obtain ⟨bound, hglobal⟩ := match_callstack_match_globalenvs prog hstack
    obtain ⟨f', tvres, tm', hcallSame, hresInj, hinj', hunmapped,
        houtOfReach, hincr, hseparated⟩ :=
      external_call_mem_inject (inj_preserves_globals prog hglobal)
        hext hinj hargsInj
    have hcallTarget : external_call ef (Genv.to_senv (tge tprog))
        tvargs tm trace tvres tm' :=
      external_call_symbols_preserved ef (Genv.to_senv (ge prog))
        (Genv.to_senv (tge tprog)) tvargs tm trace tvres tm'
        (senv_preserved prog tprog TRANSL) hcallSame
    have hmax : ∀ b ofs p, Mem.valid_block m b →
        Mem.perm m' b ofs .Max p → Mem.perm m b ofs .Max p := by
      intro b ofs p hb hp
      exact external_call_max_perm ef (Genv.to_senv (ge prog)) vargs m
        trace vres m' b ofs p hext hb hp
    have hstackBase : match_callstack prog f' m' tm'
        (.Frame cenv tfn e le te sp lo hi :: cs)
        m.nextblock tm.nextblock :=
      match_callstack_external_call prog hunmapped houtOfReach hincr
        hseparated hmax hstack (Pos.le_refl _) (Pos.le_refl _)
    have hstack' : match_callstack prog f' m' tm'
        (.Frame cenv tfn e le te sp lo hi :: cs)
        m'.nextblock tm'.nextblock :=
      match_callstack_incr_bound prog hstackBase
        (external_call_nextblock hext) (external_call_nextblock hcallSame)
    left
    refine ⟨_, Smallstep.plus_one Cminor.Step
      (.step_builtin tfn dst ef targs tk (.Vptr sp POfs.zero) te tm
        tvargs trace tvres tm' hargsEval hcallTarget), ?_⟩
    cases dst with
    | none =>
        exact .match_state htransFn rfl hinj' hstack' hcont
    | some id =>
        exact .match_state htransFn rfl hinj'
          (match_callstack_set_temp prog hresInj hstack') hcont
  case step_seq.match_state =>
    rename_i fn first second k e le m tfn ts tk sp te tm cenv xenv f
      lo hi cs sz htransFn htrans hcont hinj hstack
    simp only [transl_stmt] at htrans
    obtain ⟨tfirst, hfirst, hrest⟩ := Res.bind_inversion htrans
    obtain ⟨tsecond, hsecond, hret⟩ := Res.bind_inversion hrest
    cases hret
    left
    refine ⟨_, Smallstep.plus_one Cminor.Step
      (.step_seq tfn tfirst tsecond tk (.Vptr sp POfs.zero) te tm), ?_⟩
    exact .match_state htransFn hfirst hinj hstack
      (.match_Kseq hsecond hcont)
  case step_seq.match_state_seq =>
    rename_i fn first second k e le m tfn tfirst tk sp te tm cenv xenv f
      lo hi cs sz htransFn hfirst hcont hinj hstack
    right
    refine ⟨?_, rfl, .match_state htransFn hfirst hinj hstack hcont⟩
    simp [measure, seq_left_depth]
  case step_ifthenelse.match_state =>
    rename_i fn cond ifso ifnot k e le m v b heval hbool tfn ts tk sp te
      tm cenv xenv f lo hi cs sz htransFn htrans hcont hinj hstack
    simp only [transl_stmt] at htrans
    obtain ⟨tcond, hcond, hrest⟩ := Res.bind_inversion htrans
    obtain ⟨tifso, hifso, hrest⟩ := Res.bind_inversion hrest
    obtain ⟨tifnot, hifnot, hret⟩ := Res.bind_inversion hrest
    cases hret
    obtain ⟨tv, heval', hvinj⟩ :=
      transl_expr_correct prog tprog TRANSL hinj hstack heval hcond
    left
    refine ⟨_, Smallstep.plus_one Cminor.Step
      (.step_ifthenelse tfn tcond tifso tifnot tk (.Vptr sp POfs.zero)
        te tm tv b heval' (bool_of_val_inject hbool hvinj)), ?_⟩
    apply match_states.match_state htransFn
    · cases b <;> assumption
    · exact hinj
    · exact hstack
    · exact hcont
  case step_loop.match_state =>
    rename_i fn body k e le m tfn ts tk sp te tm cenv xenv f lo hi cs sz
      htransFn htrans hcont hinj hstack
    simp only [transl_stmt] at htrans
    obtain ⟨tbody, hbody, hret⟩ := Res.bind_inversion htrans
    cases hret
    have hloop : transl_stmt cenv xenv (.Sloop body) = .ok (.Sloop tbody) := by
      simp only [transl_stmt, hbody, Res.bind_def, Res.bind]
      rfl
    left
    refine ⟨_, Smallstep.plus_one Cminor.Step
      (.step_loop tfn tbody tk (.Vptr sp POfs.zero) te tm), ?_⟩
    exact .match_state htransFn hbody hinj hstack
      (.match_Kseq hloop hcont)
  case step_block.match_state =>
    rename_i fn body k e le m tfn ts tk sp te tm cenv xenv f lo hi cs sz
      htransFn htrans hcont hinj hstack
    simp only [transl_stmt] at htrans
    obtain ⟨tbody, hbody, hret⟩ := Res.bind_inversion htrans
    cases hret
    left
    refine ⟨_, Smallstep.plus_one Cminor.Step
      (.step_block tfn tbody tk (.Vptr sp POfs.zero) te tm), ?_⟩
    exact .match_state htransFn hbody hinj hstack (.match_Kblock hcont)
  case step_exit_seq.match_state =>
    rename_i fn depth stmt k e le m tfn ts tk sp te tm cenv xenv f lo hi
      cs sz htransFn htrans hcont hinj hstack
    cases htrans
    left
    exact simulate_exit_seq prog tprog htransFn hinj hstack hcont
  case step_exit_block_0.match_state =>
    rename_i fn k e le m tfn ts tk sp te tm cenv xenv f lo hi cs sz
      htransFn htrans hcont hinj hstack
    cases htrans
    left
    exact simulate_exit_block_zero prog tprog htransFn hinj hstack hcont
  case step_exit_block_succ.match_state =>
    rename_i fn depth k e le m tfn ts tk sp te tm cenv xenv f lo hi cs sz
      htransFn htrans hcont hinj hstack
    cases htrans
    left
    exact simulate_exit_block_succ prog tprog htransFn hinj hstack hcont
  case step_switch.match_state =>
    rename_i fn isLong arg cases k e le m v n heval harg tfn ts tk sp te tm
      cenv xenv f lo hi cs sz htransFn htrans hcont hinj hstack
    cases htable : switch_table cases 0 with
    | mk table default =>
        simp only [transl_stmt, htable] at htrans
        obtain ⟨targ, hargTrans, hlabels⟩ := Res.bind_inversion htrans
        obtain ⟨tv, heval', hvinj⟩ :=
          transl_expr_correct prog tprog TRANSL hinj hstack heval hargTrans
        have harg' : switch_argument isLong tv n := by
          cases harg <;> cases hvinj <;> constructor
        obtain ⟨tk₁, hlabelsCont, hdescent⟩ :=
          switch_descent (tprog := tprog) (k := tk) hlabels
        have htail := switch_table_select n cases
        rw [htable] at htail
        obtain ⟨tk₂, hascent, hselectedCont⟩ :=
          switch_ascent (tprog := tprog) (fn := tfn)
            (sp := .Vptr sp POfs.zero) (e := te) (m := tm)
            htail hlabelsCont
        obtain ⟨body', ts', hselectedTrans⟩ :=
          transl_lblstmt_suffix htail hlabels
        obtain ⟨target₂, hfinish, hmatch₂⟩ :=
          switch_match_states prog tprog htransFn hselectedTrans hinj hstack
            hcont hselectedCont
        have hafterSwitch : Smallstep.Star Cminor.Step (tge tprog)
            (Cminor.State.State tfn
              (.Sswitch isLong targ table default) tk₁
              (.Vptr sp POfs.zero) te tm) E0 target₂ := by
          apply Smallstep.Star.step
            (.step_switch tfn isLong targ table default tk₁
              (.Vptr sp POfs.zero) te tm tv n heval' harg')
          · exact Smallstep.star_trans Cminor.Step hascent
              (Smallstep.plus_star Cminor.Step hfinish) rfl
          · rfl
        left
        exact ⟨target₂, Smallstep.plus_star_trans Cminor.Step
          (hdescent tfn (.Vptr sp POfs.zero) te tm) hafterSwitch rfl,
          hmatch₂⟩
  case step_return_0.match_state =>
    rename_i fn k e le m m' hfree tfn ts tk sp te tm cenv xenv f lo hi
      cs sz htransFn htrans hcont hinj hstack
    cases htrans
    obtain ⟨tm', hfreeTarget, hstack', hinj'⟩ :=
      match_callstack_freelist prog hinj hfree hstack
    left
    refine ⟨_, Smallstep.plus_one Cminor.Step
      (.step_return_0 tfn tk sp te tm tm' hfreeTarget), ?_⟩
    exact .match_returnstate hinj' hstack' (match_call_cont hcont)
      (.val_inject_undef _)
  case step_return_1.match_state =>
    rename_i fn arg k e le m v m' heval hfree tfn ts tk sp te tm cenv
      xenv f lo hi cs sz htransFn htrans hcont hinj hstack
    simp only [transl_stmt] at htrans
    obtain ⟨targ, harg, hret⟩ := Res.bind_inversion htrans
    cases hret
    obtain ⟨tv, heval', hvinj⟩ :=
      transl_expr_correct prog tprog TRANSL hinj hstack heval harg
    obtain ⟨tm', hfreeTarget, hstack', hinj'⟩ :=
      match_callstack_freelist prog hinj hfree hstack
    left
    refine ⟨_, Smallstep.plus_one Cminor.Step
      (.step_return_1 tfn targ tk sp te tm tv tm' heval' hfreeTarget), ?_⟩
    exact .match_returnstate hinj' hstack' (match_call_cont hcont) hvinj
  case step_label.match_state =>
    rename_i fn lbl body k e le m tfn ts tk sp te tm cenv xenv f lo hi cs
      sz htransFn htrans hcont hinj hstack
    simp only [transl_stmt] at htrans
    obtain ⟨tbody, hbody, hret⟩ := Res.bind_inversion htrans
    cases hret
    left
    refine ⟨_, Smallstep.plus_one Cminor.Step
      (.step_label tfn lbl tbody tk (.Vptr sp POfs.zero) te tm), ?_⟩
    exact .match_state htransFn hbody hinj hstack hcont
  case step_goto.match_state =>
    rename_i fn lbl k e le m body k' hfind tfn ts tk sp te tm cenv xenv f
      lo hi cs sz htransFn htrans hcont hinj hstack
    cases htrans
    obtain ⟨tbody, tk', xenv', hfind', hbody, hcont'⟩ :=
      transl_find_label_body htransFn hcont hfind
    left
    refine ⟨_, Smallstep.plus_one Cminor.Step
      (.step_goto tfn lbl tk (.Vptr sp POfs.zero) te tm tbody tk' hfind'), ?_⟩
    exact .match_state htransFn hbody hinj hstack hcont'
  case step_internal_function.match_callstate =>
    rename_i fn vargs k m m₁ e le hsourceArgs hvars hparams hdisjoint
      halloc hbind tfd targs tk tm f cs cenv htrans hargs hcont hcall
      hinj hstack
    simp only [transl_fundef, transf_partial_fundef] at htrans
    cases hfunction : transl_function fn with
    | error msg => simp [hfunction] at htrans
    | ok tfn =>
        simp only [hfunction, Res.bind_def, Res.bind] at htrans
        cases htrans
        unfold transl_function at hfunction
        cases hbuild : build_compilenv fn with
        | mk builtCenv size =>
            simp only [hbuild] at hfunction
            split at hfunction
            next hrepresentable =>
              have hfunbody := hfunction
              unfold transl_funbody at hfunbody
              obtain ⟨tbody, hbody, hret⟩ := Res.bind_inversion hfunbody
              cases hret
              let targetFn : Cminor.Function := {
                fn_sig := fn.fn_sig
                fn_params := fn.fn_params
                fn_vars := fn.fn_temps
                fn_stackspace := size
                fn_body := tbody
              }
              have hfunction' : transl_funbody builtCenv size fn = .ok targetFn := by
                simpa [targetFn] using hfunction
              have hbuild' : build_compilenv fn =
                  (builtCenv, targetFn.fn_stackspace) := by
                simpa [targetFn] using hbuild
              let targetEnv := Cminor.set_locals fn.fn_temps
                (Cminor.set_params targs fn.fn_params)
              cases htargetAlloc : Mem.alloc tm 0 size with
              | mk tm' sp =>
                  obtain ⟨f', hstack', hinj'⟩ :=
                    match_callstack_function_entry (fn := fn) (tf := targetFn)
                      (cenv := builtCenv) prog hbuild'
                      hrepresentable hvars hparams hdisjoint halloc hbind
                      hargs htargetAlloc hstack hinj
                  have htargetArgs : Val.has_argtype_list targs
                      fn.fn_sig.sig_args :=
                    Val.has_argtype_list_inject f vargs fn.fn_sig.sig_args
                      targs hsourceArgs hargs
                  have hcont' : match_cont k tk builtCenv [] cs := by
                    cases hcont with
                    | match_Kstop _ _ => exact .match_Kstop builtCenv []
                    | match_Kseq => contradiction
                    | match_Kseq2 => contradiction
                    | match_Kcall hcaller hinner =>
                        exact .match_Kcall hcaller hinner
                  left
                  refine ⟨_, Smallstep.plus_one Cminor.Step
                    (.step_internal_function targetFn targs tk tm tm' sp targetEnv
                      htargetArgs htargetAlloc rfl), ?_⟩
                  exact .match_state hfunction' hbody hinj' hstack' hcont'
            next _ => simp at hfunction
  case step_external_function.match_callstate =>
    rename_i trace ef vargs k m vres m' hext tfd targs tk tm f cs cenv
      htrans hargs hcont hcall hinj hstack
    simp [transl_fundef, transf_partial_fundef] at htrans
    cases htrans
    obtain ⟨bound, hglobal⟩ := match_callstack_match_globalenvs prog hstack
    obtain ⟨f', tvres, tm', hcallSame, hresInj, hinj', hunmapped,
        houtOfReach, hincr, hseparated⟩ :=
      external_call_mem_inject (inj_preserves_globals prog hglobal)
        hext hinj hargs
    have hcallTarget : external_call ef (Genv.to_senv (tge tprog))
        targs tm trace tvres tm' :=
      external_call_symbols_preserved ef (Genv.to_senv (ge prog))
        (Genv.to_senv (tge tprog)) targs tm trace tvres tm'
        (senv_preserved prog tprog TRANSL) hcallSame
    have hmax : ∀ b ofs p, Mem.valid_block m b →
        Mem.perm m' b ofs .Max p → Mem.perm m b ofs .Max p := by
      intro b ofs p hb hp
      exact external_call_max_perm ef (Genv.to_senv (ge prog)) vargs m
        trace vres m' b ofs p hext hb hp
    have hstackBase : match_callstack prog f' m' tm' cs
        m.nextblock tm.nextblock :=
      match_callstack_external_call prog hunmapped houtOfReach hincr
        hseparated hmax hstack (Pos.le_refl _) (Pos.le_refl _)
    have hstack' : match_callstack prog f' m' tm' cs
        m'.nextblock tm'.nextblock :=
      match_callstack_incr_bound prog hstackBase
        (external_call_nextblock hext) (external_call_nextblock hcallSame)
    left
    refine ⟨_, Smallstep.plus_one Cminor.Step
      (.step_external_function ef targs tk tm trace tvres tm' hcallTarget), ?_⟩
    exact .match_returnstate hinj' hstack' hcont hresInj
  case step_return.match_returnstate =>
    rename_i v dst fn e le k m tv tk tm f cs cenv hresult hcont hinj hstack
    cases hcont with
    | match_Kcall htransFn hinner =>
        left
        refine ⟨_, Smallstep.plus_one Cminor.Step
          (.step_return tv dst _ _ _ _ tm), ?_⟩
        cases dst with
        | none =>
            exact .match_state htransFn rfl hinj hstack hinner
        | some id =>
            exact .match_state htransFn rfl hinj
              (match_callstack_set_temp prog hresult hstack) hinner

omit TRANSL [ExternalCalls] in
/-- `Cminorgenproof.match_globalenvs_init`. -/
theorem match_globalenvs_init {m : Mem}
    (hinit : Genv.init_mem prog = some m) :
    match_globalenvs prog (Mem.flat_inj m.nextblock) m.nextblock := by
  apply match_globalenvs.intro
  · intro b hb
    simp [Mem.flat_inj, hb]
  · intro b₁ b₂ delta hmap _
    unfold Mem.flat_inj at hmap
    split at hmap
    · have hpair : (b₁, 0) = (b₂, delta) := Option.some.inj hmap
      exact congrArg Prod.fst hpair
    · contradiction
  · intro id b hfind
    exact Genv.find_symbol_not_fresh prog hinit hfind
  · intro b fd hfind
    exact Genv.find_funct_ptr_not_fresh prog hinit hfind
  · intro b gv hfind
    exact Genv.find_var_info_not_fresh prog hinit hfind

omit [ExternalCalls] in
/-- `Cminorgenproof.transl_initial_states`. -/
theorem transl_initial_states {source : Csharpminor.State}
    (hinit : Csharpminor.InitialState prog source) :
    ∃ target, Cminor.InitialState tprog target ∧
      match_states prog source target := by
  cases hinit with
  | initial_state_intro b fd m₀ hmem hsymbol hfind hsig =>
      obtain ⟨tfd, hfindTarget, htrans⟩ :=
        function_ptr_translated prog tprog TRANSL hfind
      refine ⟨.Callstate tfd [] .Kstop m₀, ?_, ?_⟩
      · apply Cminor.InitialState.initial_state_intro b tfd m₀
        · exact Genv.init_mem_transf_partial transl_fundef TRANSL hmem
        · rw [match_program_main TRANSL,
            symbols_preserved prog tprog TRANSL]
          exact hsymbol
        · exact hfindTarget
        · exact (sig_preserved htrans).trans hsig
      · apply match_states.match_callstate (cenv := PTree.empty Int)
          (cs := []) (f := Mem.flat_inj m₀.nextblock)
        · exact htrans
        · exact Genv.initmem_inject prog hmem
        · exact .nil m₀.nextblock m₀.nextblock m₀.nextblock
            (match_globalenvs_init prog hmem) (Pos.le_refl _) (Pos.le_refl _)
        · exact .match_Kstop (PTree.empty Int) []
        · trivial
        · exact .inject_list_nil

omit [ExternalCalls] TRANSL in
/-- `Cminorgenproof.transl_final_states`. -/
theorem transl_final_states {source : Csharpminor.State}
    {target : Cminor.State} {result : Int32}
    (hmatch : match_states prog source target)
    (hfinal : Csharpminor.FinalState source result) :
    Cminor.FinalState target result := by
  cases hfinal
  cases hmatch with
  | match_returnstate hinj hstack hcont hresult =>
      cases hcont
      cases hresult
      exact .final_state_intro result _

/-- `Cminorgenproof.transl_program_correct`. -/
theorem transl_program_correct :
    Smallstep.ForwardSimulation (Csharpminor.semantics prog)
      (Cminor.semantics tprog) := by
  apply Smallstep.forward_simulation_star
  · exact (senv_preserved prog tprog TRANSL).2.1
  · exact fun _ hinit => transl_initial_states prog tprog TRANSL hinit
  · exact fun _ _ _ hmatch hfinal => transl_final_states prog hmatch hfinal
  · exact fun _ _ _ hstep _ hmatch =>
      transl_step_correct prog tprog TRANSL hstep hmatch

end Translation

end Cminorgenproof
end LCC
