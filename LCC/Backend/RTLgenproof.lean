/-
  LCC — Lean C Compiler
  Port of CompCert `backend/RTLgenproof.v`.
-/
import LCC.Backend.RTLgenspec
import LCC.Common.Linking

namespace LCC
namespace RTLgenproof

open RTLgen RTLgenspec CminorSel RTL Smallstep

private def resultValue {A : Type u} {s : state} : res A s → Option A
  | .Error _ => none
  | .OK value _ _ => some value

/-! ## Correspondence between Cminor environments and RTL register sets -/

/-- `RTLgenproof.map_wf`. -/
structure map_wf (map : mapping) : Prop where
  inj : ∀ id₁ id₂ r,
    PTree.get id₁ map.map_vars = some r →
    PTree.get id₂ map.map_vars = some r → id₁ = id₂
  disj : ∀ id r,
    PTree.get id map.map_vars = some r → r ∈ map.map_letvars → False

/-- `RTLgenproof.init_mapping_wf`. -/
theorem init_mapping_wf : map_wf init_mapping := by
  constructor
  · intro id₁ id₂ r h₁
    simp [init_mapping] at h₁
  · intro id r h
    simp [init_mapping] at h

/-- `RTLgenproof.add_var_wf`. -/
theorem add_var_wf {s₁ s₂ : state} {map map' : mapping}
    {name : Ident} {r : reg} {i : state_incr s₁ s₂}
    (hadd : add_var map name s₁ = .OK (r, map') s₂ i)
    (hwf : map_wf map) (hvalid : map_valid map s₁) :
    map_wf map' := by
  unfold add_var at hadd
  obtain ⟨fresh, smid, i₁, i₂, hnew, hret⟩ :=
    bind_inversion new_reg
      (fun fresh => ret
        (fresh, ⟨PTree.set name fresh map.map_vars, map.map_letvars⟩))
      (r, map') s₁ s₂ i hadd
  unfold ret at hret
  cases hret
  have hfresh : ¬reg_in_map map r :=
    new_reg_not_in_map hnew hvalid
  constructor
  · intro id₁ id₂ x h₁ h₂
    by_cases h₁n : id₁ = name
    · subst id₁
      rw [PTree.gss] at h₁
      cases h₁
      by_cases h₂n : id₂ = name
      · exact h₂n.symm
      · rw [PTree.gso _ _ _ _ h₂n] at h₂
        exact (hfresh (Or.inl ⟨id₂, h₂⟩)).elim
    · rw [PTree.gso _ _ _ _ h₁n] at h₁
      by_cases h₂n : id₂ = name
      · subst id₂
        rw [PTree.gss] at h₂
        cases h₂
        exact (hfresh (Or.inl ⟨id₁, h₁⟩)).elim
      · rw [PTree.gso _ _ _ _ h₂n] at h₂
        exact hwf.inj id₁ id₂ x h₁ h₂
  · intro id x hget hmem
    by_cases hid : id = name
    · subst id
      rw [PTree.gss] at hget
      cases hget
      exact hfresh (Or.inr hmem)
    · rw [PTree.gso _ _ _ _ hid] at hget
      exact hwf.disj id x hget hmem

private theorem add_var_other {s₁ s₂ : state} {map map' : mapping}
    {name other : Ident} {r : reg} {i : state_incr s₁ s₂}
    (hadd : add_var map name s₁ = .OK (r, map') s₂ i)
    (hne : other ≠ name) :
    PTree.get other map'.map_vars = PTree.get other map.map_vars := by
  unfold add_var at hadd
  obtain ⟨fresh, smid, i₁, i₂, hnew, hret⟩ :=
    bind_inversion new_reg
      (fun fresh => ret
        (fresh, ⟨PTree.set name fresh map.map_vars, map.map_letvars⟩))
      (r, map') s₁ s₂ i hadd
  unfold ret at hret
  cases hret
  exact PTree.gso other name r map.map_vars hne

private theorem add_var_fresh {s₁ s₂ : state} {map map' : mapping}
    {name : Ident} {r : reg} {i : state_incr s₁ s₂}
    (hadd : add_var map name s₁ = .OK (r, map') s₂ i) :
    reg_fresh r s₁ := by
  unfold add_var at hadd
  obtain ⟨fresh, smid, i₁, i₂, hnew, hret⟩ :=
    bind_inversion new_reg
      (fun fresh => ret
        (fresh, ⟨PTree.set name fresh map.map_vars, map.map_letvars⟩))
      (r, map') s₁ s₂ i hadd
  unfold ret at hret
  cases hret
  exact new_reg_fresh hnew

/-- `RTLgenproof.add_vars_wf`. -/
theorem add_vars_wf {names : List Ident} {s₁ s₂ : state}
    {map map' : mapping} {rl : List reg} {i : state_incr s₁ s₂}
    (hadd : add_vars map names s₁ = .OK (rl, map') s₂ i)
    (hwf : map_wf map) (hvalid : map_valid map s₁) :
    map_wf map' := by
  induction names generalizing s₁ s₂ map map' rl i with
  | nil =>
      simp only [add_vars, ret] at hadd
      cases hadd
      exact hwf
  | cons name names ih =>
      simp only [add_vars] at hadd
      obtain ⟨regs, map₁, smid, i₁, i₂, hrest, hadd₁⟩ :=
        bind2_inversion (add_vars map names)
          (fun regs map₁ => RTLgen.bind (add_var map₁ name)
            (fun result => ret (result.1 :: regs, result.2)))
          (rl, map') s₁ s₂ i hadd
      obtain ⟨result, smid₂, j₁, j₂, hvar, hret⟩ :=
        bind_inversion (add_var map₁ name)
          (fun result => ret (result.1 :: regs, result.2))
          (rl, map') smid s₂ i₂ hadd₁
      obtain ⟨fresh, finalMap⟩ := result
      unfold ret at hret
      cases hret
      obtain ⟨_, hvalid₁⟩ := add_vars_valid names hrest hvalid
      exact add_var_wf hvar (ih hrest hwf hvalid) hvalid₁

/-- `RTLgenproof.add_letvar_wf`. -/
theorem add_letvar_wf {map : mapping} {r : reg}
    (hwf : map_wf map) (hnot : ¬reg_in_map map r) :
    map_wf (add_letvar map r) := by
  constructor
  · exact hwf.inj
  · intro id x hget hmem
    simp only [add_letvar, List.mem_cons] at hmem
    rcases hmem with rfl | hmem
    · exact hnot (Or.inl ⟨id, hget⟩)
    · exact hwf.disj id x hget hmem

/-- `RTLgenproof.match_env`. -/
structure match_env (map : mapping) (e : env) (le : Letenv)
    (rs : regset) : Prop where
  vars : ∀ id v, PTree.get id e = some v →
    ∃ r, PTree.get id map.map_vars = some r ∧ Val.lessdef v (rs # r)
  letvars : Val.lessdef_list le (rs ## map.map_letvars)

/-- `RTLgenproof.match_env_find_var`. -/
theorem match_env_find_var {map : mapping} {e : env} {le : Letenv}
    {rs : regset} {id : Ident} {v : Val} {r : reg}
    (hmatch : match_env map e le rs) (henv : PTree.get id e = some v)
    (hmap : PTree.get id map.map_vars = some r) :
    Val.lessdef v (rs # r) := by
  obtain ⟨r', hmap', hval⟩ := hmatch.vars id v henv
  have : r' = r := by rw [hmap] at hmap'; cases hmap'; rfl
  simpa [this] using hval

private theorem lessdef_list_getElem? {xs ys : List Val}
    (hless : Val.lessdef_list xs ys) {idx : Nat} {x y : Val}
    (hx : xs[idx]? = some x) (hy : ys[idx]? = some y) :
    Val.lessdef x y := by
  induction hless generalizing idx with
  | lessdef_list_nil => simp at hx
  | lessdef_list_cons hhead htail ih =>
      cases idx with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hx hy
          subst x
          subst y
          exact hhead
      | succ idx =>
          simp only [List.getElem?_cons_succ] at hx hy
          exact ih hx hy

/-- `RTLgenproof.match_env_find_letvar`. -/
theorem match_env_find_letvar {map : mapping} {e : env} {le : Letenv}
    {rs : regset} {idx : Nat} {v : Val} {r : reg}
    (hmatch : match_env map e le rs) (hlet : le[idx]? = some v)
    (hmap : map.map_letvars[idx]? = some r) :
    Val.lessdef v (rs # r) := by
  apply lessdef_list_getElem? hmatch.letvars hlet
  rw [List.getElem?_map, hmap]
  rfl

/-- `RTLgenproof.match_env_invariant`. -/
theorem match_env_invariant {map : mapping} {e : env} {le : Letenv}
    {rs rs' : regset} (hmatch : match_env map e le rs)
    (hpres : ∀ r, reg_in_map map r → rs' # r = rs # r) :
    match_env map e le rs' := by
  constructor
  · intro id v henv
    obtain ⟨r, hmap, hval⟩ := hmatch.vars id v henv
    exact ⟨r, hmap, by rw [hpres r (Or.inl ⟨id, hmap⟩)]; exact hval⟩
  · have hmaps : rs' ## map.map_letvars = rs ## map.map_letvars := by
      apply List.map_congr_left
      intro r hr
      exact hpres r (Or.inr hr)
    rw [hmaps]
    exact hmatch.letvars

/-- `RTLgenproof.match_env_update_temp`. -/
theorem match_env_update_temp {map : mapping} {e : env} {le : Letenv}
    {rs : regset} {r : reg} {v : Val}
    (hmatch : match_env map e le rs) (hnot : ¬reg_in_map map r) :
    match_env map e le (rs # r <- v) := by
  apply match_env_invariant hmatch
  intro x hx
  rw [Regmap.gso]
  intro heq
  subst x
  exact hnot hx

/-- `RTLgenproof.match_env_update_var`. -/
theorem match_env_update_var {map : mapping} {e : env} {le : Letenv}
    {rs : regset} {id : Ident} {r : reg} {v tv : Val}
    (hless : Val.lessdef v tv) (hwf : map_wf map)
    (hmap : PTree.get id map.map_vars = some r)
    (hmatch : match_env map e le rs) :
    match_env map (PTree.set id v e) le (rs # r <- tv) := by
  constructor
  · intro id' v' henv
    by_cases hid : id' = id
    · subst id'
      rw [PTree.gss] at henv
      cases henv
      exact ⟨r, hmap, by rw [Regmap.gss]; exact hless⟩
    · rw [PTree.gso _ _ _ _ hid] at henv
      obtain ⟨r', hmap', hval⟩ := hmatch.vars id' v' henv
      refine ⟨r', hmap', ?_⟩
      have hne : r' ≠ r := by
        intro heq
        subst r'
        exact hid (hwf.inj id' id r hmap' hmap)
      rw [Regmap.gso r' r tv rs hne]
      exact hval
  · have hmaps :
        (rs # r <- tv) ## map.map_letvars = rs ## map.map_letvars := by
      apply List.map_congr_left
      intro x hx
      rw [Regmap.gso]
      intro heq
      subst x
      exact hwf.disj id r hmap hx
    rw [hmaps]
    exact hmatch.letvars

/-- `RTLgenproof.match_env_update_dest`. -/
theorem match_env_update_dest {map : mapping} {e : env} {le : Letenv}
    {rs : regset} {dst : Option Ident} {r : reg} {v tv : Val}
    (hless : Val.lessdef v tv) (hwf : map_wf map)
    (hok : reg_map_ok map r dst) (hmatch : match_env map e le rs) :
    match_env map (Cminor.set_optvar dst v e) le (rs # r <- tv) := by
  cases hok with
  | reg_map_ok_novar hnot =>
      exact match_env_update_temp hmatch hnot
  | reg_map_ok_somevar id hget =>
      exact match_env_update_var hless hwf hget hmatch

/-- `RTLgenproof.match_env_update_res`. -/
theorem match_env_update_res {map : mapping} {res : BuiltinRes Ident}
    {v : Val} {e : env} {le : Letenv} {tres : BuiltinRes reg}
    {tv : Val} {rs : regset} (hless : Val.lessdef v tv)
    (hwf : map_wf map) (hres : tr_builtin_res map res tres)
    (hmatch : match_env map e le rs) :
    match_env map (set_builtin_res res v e) le
      (regmap_setres tres tv rs) := by
  cases hres with
  | tr_builtin_res_var id r hget =>
      exact match_env_update_var hless hwf hget hmatch
  | tr_builtin_res_none => exact hmatch
  | tr_builtin_res_fresh r hnot =>
      exact match_env_update_temp hmatch hnot

/-- `RTLgenproof.match_env_bind_letvar`. -/
theorem match_env_bind_letvar {map : mapping} {e : env} {le : Letenv}
    {rs : regset} {r : reg} {v : Val} (hmatch : match_env map e le rs)
    (hval : Val.lessdef v (rs # r)) :
    match_env (add_letvar map r) e (v :: le) rs := by
  constructor
  · exact hmatch.vars
  · exact .lessdef_list_cons hval hmatch.letvars

/-- `RTLgenproof.match_env_unbind_letvar`. -/
theorem match_env_unbind_letvar {map : mapping} {e : env} {le : Letenv}
    {rs : regset} {r : reg} {v : Val}
    (hmatch : match_env (add_letvar map r) e (v :: le) rs) :
    match_env map e le rs := by
  constructor
  · exact hmatch.vars
  · cases hmatch.letvars with
    | lessdef_list_cons _ htail => exact htail

/-- `RTLgenproof.match_env_empty`. -/
theorem match_env_empty {map : mapping} (hempty : map.map_letvars = []) :
    match_env map (PTree.empty Val) [] (Regmap.init .Vundef) := by
  constructor
  · intro id v hget
    rw [PTree.gempty] at hget
    contradiction
  · rw [hempty]
    exact .lessdef_list_nil

/-! ## Initial environments -/

private theorem init_regs_nil (regs : List reg) :
    init_regs [] regs = Regmap.init Vundef := by
  cases regs <;> rfl

/-- `RTLgenproof.match_set_params_init_regs`. -/
theorem match_set_params_init_regs {ids : List Ident} {rl : List reg}
    {s₁ s₂ : state} {map₂ : mapping} {vl tvl : List Val}
    {i : state_incr s₁ s₂}
    (hadd : add_vars init_mapping ids s₁ = .OK (rl, map₂) s₂ i)
    (hless : Val.lessdef_list vl tvl) :
    match_env map₂ (Cminor.set_params vl ids) [] (init_regs tvl rl) ∧
      ∀ r, reg_fresh r s₂ → init_regs tvl rl # r = .Vundef := by
  induction ids generalizing rl s₁ s₂ map₂ vl tvl i with
  | nil =>
      simp only [add_vars, ret] at hadd
      cases hadd
      constructor
      · simpa [Cminor.set_params, init_regs] using
          (match_env_empty (map := init_mapping) rfl)
      · intro r _
        simp [init_regs]
  | cons id ids ih =>
      simp only [add_vars] at hadd
      obtain ⟨regs, map₁, smid, i₁, i₂, hrest, hnext⟩ :=
        bind2_inversion (add_vars init_mapping ids)
          (fun regs map₁ => RTLgen.bind (add_var map₁ id)
            (fun result => ret (result.1 :: regs, result.2)))
          (rl, map₂) s₁ s₂ i hadd
      obtain ⟨result, slast, j₁, j₂, hone, hret⟩ :=
        bind_inversion (add_var map₁ id)
          (fun result => ret (result.1 :: regs, result.2))
          (rl, map₂) smid s₂ i₂ hnext
      obtain ⟨fresh, finalMap⟩ := result
      dsimp only [Prod.fst, Prod.snd] at *
      have hvalue : (fresh :: regs, finalMap) = (rl, map₂) := by
        have := congrArg resultValue hret
        simpa [resultValue, ret] using this
      have hregsEq : fresh :: regs = rl := congrArg Prod.fst hvalue
      have hmapEq : finalMap = map₂ := congrArg Prod.snd hvalue
      have hfresh : reg_fresh fresh smid := by
        unfold add_var at hone
        obtain ⟨newr, snew, k₁, k₂, hnew, hdone⟩ :=
          bind_inversion new_reg
            (fun r => ret
              (r, ⟨PTree.set id r map₁.map_vars, map₁.map_letvars⟩))
            (fresh, finalMap) smid slast j₁ hone
        unfold ret at hdone
        cases hdone
        exact new_reg_fresh hnew
      have hletvars : finalMap.map_letvars = [] := by
        exact (add_var_letenv hone).trans
          ((add_vars_letenv ids hrest).trans rfl)
      have hfind : PTree.get id map₂.map_vars = some fresh := by
        rw [← hmapEq]
        exact add_var_find hone
      have hother : ∀ name, name ≠ id →
          PTree.get name map₂.map_vars = PTree.get name map₁.map_vars := by
        intro name hname
        rw [← hmapEq]
        exact add_var_other hone hname
      have hletvars₂ : map₂.map_letvars = [] := by
        rw [← hmapEq]
        exact hletvars
      unfold ret at hret
      cases hret
      obtain ⟨_, hmap₁⟩ :=
        add_vars_valid ids hrest (init_mapping_valid s₁)
      cases hless with
      | lessdef_list_nil =>
          obtain ⟨hmatch, _⟩ := ih hrest (.lessdef_list_nil)
          constructor
          · constructor
            · intro name value henv
              simp only [Cminor.set_params] at henv
              by_cases hname : name = id
              · subst name
                rw [PTree.gss] at henv
                cases henv
                exact ⟨fresh, hfind, .lessdef_refl _⟩
              · rw [PTree.gso _ _ _ _ hname] at henv
                obtain ⟨r, hget, hval⟩ := hmatch.vars name value henv
                exact ⟨r, by rw [hother name hname]; exact hget, by
                    rw [← hregsEq, init_regs_nil, Regmap.gi]
                    rw [init_regs_nil, Regmap.gi] at hval
                    exact hval⟩
            · rw [hletvars₂]
              exact .lessdef_list_nil
          · intro r _
            rw [← hregsEq, init_regs_nil]
            exact Regmap.gi r Vundef
      | lessdef_list_cons hhead htail =>
          obtain ⟨hmatch, hundef⟩ := ih hrest htail
          constructor
          · constructor
            · intro name value henv
              simp only [Cminor.set_params] at henv
              by_cases hname : name = id
              · subst name
                rw [PTree.gss] at henv
                cases henv
                exact ⟨fresh, hfind, by
                  rw [← hregsEq]
                  rw [init_regs, Regmap.gss]
                  exact hhead⟩
              · rw [PTree.gso _ _ _ _ hname] at henv
                obtain ⟨r, hget, hval⟩ := hmatch.vars name value henv
                have hrvalid : reg_valid r smid :=
                  hmap₁ r (Or.inl ⟨name, hget⟩)
                have hrne : r ≠ fresh :=
                  valid_fresh_different hrvalid hfresh
                exact ⟨r, by rw [hother name hname]; exact hget, by
                    rw [← hregsEq]
                    rw [init_regs, Regmap.gso r fresh _ _ hrne]
                    exact hval⟩
            · rw [hletvars₂]
              exact .lessdef_list_nil
          · intro r hfr
            rw [← hregsEq]
            rw [init_regs, Regmap.gso]
            · apply hundef r
              exact reg_fresh_decr j₁ hfr
            · intro heq
              subst r
              obtain ⟨hr, _⟩ := add_var_valid hone hmap₁
              exact hfr hr

/-- `RTLgenproof.match_set_locals`. -/
theorem match_set_locals {map₁ : mapping} {s₁ : state}
    (hwf : map_wf map₁) {ids : List Ident} {rl : List reg}
    {map₂ : mapping} {s₂ : state} {e : env} {le : Letenv}
    {rs : regset} {i : state_incr s₁ s₂}
    (hmatch : match_env map₁ e le rs)
    (hundef : ∀ r, reg_fresh r s₁ → rs # r = Vundef)
    (hadd : add_vars map₁ ids s₁ = .OK (rl, map₂) s₂ i) :
    match_env map₂ (Cminor.set_locals ids e) le rs := by
  induction ids generalizing map₁ s₁ rl map₂ s₂ e le rs i with
  | nil =>
      simp only [add_vars, ret] at hadd
      cases hadd
      exact hmatch
  | cons id ids ih =>
      simp only [add_vars] at hadd
      obtain ⟨regs, midMap, smid, i₁, i₂, hrest, hnext⟩ :=
        bind2_inversion (add_vars map₁ ids)
          (fun regs midMap => RTLgen.bind (add_var midMap id)
            (fun result => ret (result.1 :: regs, result.2)))
          (rl, map₂) s₁ s₂ i hadd
      obtain ⟨result, slast, j₁, j₂, hone, hret⟩ :=
        bind_inversion (add_var midMap id)
          (fun result => ret (result.1 :: regs, result.2))
          (rl, map₂) smid s₂ i₂ hnext
      obtain ⟨fresh, finalMap⟩ := result
      dsimp only [Prod.fst, Prod.snd] at *
      have hvalue : (fresh :: regs, finalMap) = (rl, map₂) := by
        have := congrArg resultValue hret
        simpa [resultValue, ret] using this
      have hmapEq : finalMap = map₂ := congrArg Prod.snd hvalue
      have hfind : PTree.get id map₂.map_vars = some fresh := by
        rw [← hmapEq]
        exact add_var_find hone
      have hother : ∀ name, name ≠ id →
          PTree.get name map₂.map_vars =
            PTree.get name midMap.map_vars := by
        intro name hname
        rw [← hmapEq]
        exact add_var_other hone hname
      have hletvars : map₂.map_letvars = midMap.map_letvars := by
        rw [← hmapEq]
        exact add_var_letenv hone
      have hfresh : reg_fresh fresh smid := add_var_fresh hone
      have hfresh₁ : reg_fresh fresh s₁ := reg_fresh_decr i₁ hfresh
      have hfreshVal : rs # fresh = Vundef := hundef fresh hfresh₁
      unfold ret at hret
      cases hret
      have hmid :
          match_env midMap (Cminor.set_locals ids e) le rs :=
        ih hwf hmatch hundef hrest
      constructor
      · intro name value henv
        simp only [Cminor.set_locals] at henv
        by_cases hname : name = id
        · subst name
          rw [PTree.gss] at henv
          cases henv
          exact ⟨fresh, hfind, by rw [hfreshVal]; exact .lessdef_refl _⟩
        · rw [PTree.gso _ _ _ _ hname] at henv
          obtain ⟨r, hget, hval⟩ := hmid.vars name value henv
          exact ⟨r, by rw [hother name hname]; exact hget, hval⟩
      · rw [hletvars]
        exact hmid.letvars

/-- `RTLgenproof.match_init_env_init_reg`. -/
theorem match_init_env_init_reg {params : List Ident} {s₀ : state}
    {rparams : List reg} {map₁ : mapping} {s₁ : state}
    {i₁ : state_incr s₀ s₁} {vars : List Ident} {rvars : List reg}
    {map₂ : mapping} {s₂ : state} {i₂ : state_incr s₁ s₂}
    {vparams tvparams : List Val}
    (hparams : add_vars init_mapping params s₀ =
      .OK (rparams, map₁) s₁ i₁)
    (hvars : add_vars map₁ vars s₁ = .OK (rvars, map₂) s₂ i₂)
    (hless : Val.lessdef_list vparams tvparams) :
    match_env map₂
      (Cminor.set_locals vars (Cminor.set_params vparams params)) []
      (init_regs tvparams rparams) := by
  obtain ⟨hmatch, hundef⟩ :=
    match_set_params_init_regs hparams hless
  apply match_set_locals (add_vars_wf hparams init_mapping_wf
    (init_mapping_valid s₀)) hmatch hundef hvars

/-! ## The simulation argument -/

/-- `RTLgenproof.match_prog`. -/
def match_prog [BranchPredictionOracle]
    (p : CminorSel.program) (tp : RTL.program) : Prop :=
  match_program
    (fun _ f tf => RTLgen.transl_fundef f = .ok tf) Eq p tp

/-- `RTLgenproof.transf_program_match`. -/
theorem transf_program_match [BranchPredictionOracle]
    {p : CminorSel.program} {tp : RTL.program}
    (htrans : RTLgen.transl_program p = .ok tp) : match_prog p tp := by
  exact match_transform_partial_program RTLgen.transl_fundef p tp htrans

section Correctness

variable [BranchPredictionOracle]
variable (prog : CminorSel.program) (tprog : RTL.program)
variable (TRANSL : match_prog prog tprog)
include TRANSL

private abbrev ge := Genv.globalenv prog
private abbrev tge := Genv.globalenv tprog

/-- `RTLgenproof.symbols_preserved`. -/
theorem symbols_preserved (id : Ident) :
    Genv.find_symbol (tge tprog) id = Genv.find_symbol (ge prog) id := by
  exact Genv.find_symbol_transf_partial RTLgen.transl_fundef TRANSL id

/-- `RTLgenproof.function_ptr_translated`. -/
theorem function_ptr_translated {b : Block} {f : CminorSel.fundef}
    (hfind : Genv.find_funct_ptr (ge prog) b = some f) :
    ∃ tf, Genv.find_funct_ptr (tge tprog) b = some tf ∧
      RTLgen.transl_fundef f = .ok tf := by
  exact Genv.find_funct_ptr_transf_partial RTLgen.transl_fundef TRANSL hfind

/-- `RTLgenproof.functions_translated`. -/
theorem functions_translated {v : Val} {f : CminorSel.fundef}
    (hfind : Genv.find_funct (ge prog) v = some f) :
    ∃ tf, Genv.find_funct (tge tprog) v = some tf ∧
      RTLgen.transl_fundef f = .ok tf := by
  exact Genv.find_funct_transf_partial RTLgen.transl_fundef TRANSL hfind

omit TRANSL in
/-- `RTLgenproof.sig_transl_function`. -/
theorem sig_transl_function {f : CminorSel.fundef} {tf : RTL.fundef}
    (htrans : RTLgen.transl_fundef f = .ok tf) :
    RTL.funsig tf = CminorSel.funsig f := by
  cases f with
  | External ef =>
      simp only [RTLgen.transl_fundef, transf_partial_fundef] at htrans
      cases htrans
      rfl
  | Internal fn =>
      simp only [RTLgen.transl_fundef, transf_partial_fundef] at htrans
      cases hfn : RTLgen.transl_function fn with
      | error msg => simp [hfn] at htrans
      | ok tfn =>
          simp only [hfn] at htrans
          cases htrans
          unfold RTLgen.transl_function at hfn
          cases hrun : RTLgen.transl_fun fn init_state with
          | Error msg => simp [hrun] at hfn
          | OK result finalState incr =>
              simp only [hrun] at hfn
              cases hfn
              rfl

/-- `RTLgenproof.senv_preserved`. -/
theorem senv_preserved :
    Senv.equiv (Genv.to_senv (ge prog)) (Genv.to_senv (tge tprog)) := by
  exact Genv.senv_transf_partial RTLgen.transl_fundef TRANSL

omit [BranchPredictionOracle] TRANSL in
/-- `RTLgenproof.tr_move_correct`. -/
theorem tr_move_correct [ExternalCalls]
    {r₁ : reg} {ns : node} {r₂ : reg} {nd : node}
    {cstack : List Stackframe} {f : RTL.Function} {sp : Val}
    {rs : regset} {m : Mem}
    (hmove : tr_move f.fn_code ns r₁ nd r₂) :
    ∃ rs',
      Star RTL.Step (tge tprog) (.State cstack f sp ns rs m) E0
        (.State cstack f sp nd rs' m) ∧
      rs' # r₂ = rs # r₁ ∧
      ∀ r, r ≠ r₂ → rs' # r = rs # r := by
  cases hmove with
  | tr_move_0 =>
      exact ⟨rs, .refl _, rfl, fun _ _ => rfl⟩
  | tr_move_1 nd r₂ hat =>
      let rs' := rs # r₂ <- rs # r₁
      refine ⟨rs', ?_, ?_, ?_⟩
      · apply star_one RTL.Step
        exact .exec_Iop cstack f sp ns rs m .Omove [r₁] r₂ nd
          (rs # r₁) hat rfl
      · exact Regmap.gss r₂ (rs # r₁) rs
      · intro r hne
        exact Regmap.gso r r₂ (rs # r₁) rs hne

end Correctness

/-! ### Transport along memory extension -/

private theorem id_valid_pointer {m₁ m₂ : Mem} (hext : Mem.extends m₁ m₂) :
    ∀ b₁ ofs b₂ delta, inject_id b₁ = some (b₂, delta) →
      Mem.valid_pointer m₁ b₁ (POfs.unsigned ofs) = true →
      Mem.valid_pointer m₂ b₂
        (POfs.unsigned (POfs.add ofs (POfs.repr delta))) = true := by
  intro b₁ ofs b₂ delta hf hp
  simp [inject_id] at hf
  obtain ⟨rfl, rfl⟩ := hf
  have hz : POfs.repr (0 : Int) = POfs.zero := rfl
  rw [hz, POfs.add_zero]
  exact Mem.valid_pointer_extends hext hp

private theorem id_weak_pointer {m₁ m₂ : Mem} (hext : Mem.extends m₁ m₂) :
    ∀ b₁ ofs b₂ delta, inject_id b₁ = some (b₂, delta) →
      Mem.weak_valid_pointer m₁ b₁ (POfs.unsigned ofs) = true →
      Mem.weak_valid_pointer m₂ b₂
        (POfs.unsigned (POfs.add ofs (POfs.repr delta))) = true := by
  intro b₁ ofs b₂ delta hf hp
  simp [inject_id] at hf
  obtain ⟨rfl, rfl⟩ := hf
  have hz : POfs.repr (0 : Int) = POfs.zero := rfl
  rw [hz, POfs.add_zero]
  exact Mem.weak_valid_pointer_extends hext hp

private theorem id_no_overflow {m : Mem} :
    ∀ b₁ ofs b₂ delta, inject_id b₁ = some (b₂, delta) →
      Mem.weak_valid_pointer m b₁ (POfs.unsigned ofs) = true →
      0 ≤ POfs.unsigned ofs + POfs.unsigned (POfs.repr delta) ∧
      POfs.unsigned ofs + POfs.unsigned (POfs.repr delta) ≤
        POfs.max_unsigned := by
  intro b₁ ofs b₂ delta hf _
  simp [inject_id] at hf
  obtain ⟨rfl, rfl⟩ := hf
  have hz : POfs.repr (0 : Int) = POfs.zero := rfl
  rw [hz]
  have hu : POfs.unsigned POfs.zero = 0 := rfl
  rw [hu]
  simpa [POfs.unsigned, POfs.max_unsigned] using
    I64.unsigned_range_2 ofs

private theorem id_different_pointers {m : Mem} :
    ∀ b₁ ofs₁ b₂ ofs₂ b₁' delta₁ b₂' delta₂,
      b₁ ≠ b₂ →
      Mem.valid_pointer m b₁ (POfs.unsigned ofs₁) = true →
      Mem.valid_pointer m b₂ (POfs.unsigned ofs₂) = true →
      inject_id b₁ = some (b₁', delta₁) →
      inject_id b₂ = some (b₂', delta₂) →
      b₁' ≠ b₂' ∨
        POfs.unsigned (POfs.add ofs₁ (POfs.repr delta₁)) ≠
          POfs.unsigned (POfs.add ofs₂ (POfs.repr delta₂)) := by
  intro b₁ ofs₁ b₂ ofs₂ b₁' delta₁ b₂' delta₂ hne _ _ hf₁ hf₂
  simp [inject_id] at hf₁ hf₂
  obtain ⟨rfl, rfl⟩ := hf₁
  obtain ⟨rfl, rfl⟩ := hf₂
  exact Or.inl hne

private theorem eval_operation_lessdef {F V : Type u}
    {ge : Genv.T F V} {sp : Val} {op : Operation}
    {vl₁ vl₂ : List Val} {v₁ : Val} {m₁ m₂ : Mem}
    (hvals : Val.lessdef_list vl₁ vl₂) (hext : Mem.extends m₁ m₂)
    (heval : eval_operation ge sp op vl₁ m₁ = some v₁) :
    ∃ v₂, eval_operation ge sp op vl₂ m₂ = some v₂ ∧
      Val.lessdef v₁ v₂ := by
  obtain ⟨v₂, heval₂, hinj⟩ := eval_operation_inj ge ge
    (id_valid_pointer hext) (id_weak_pointer hext) id_no_overflow
    id_different_pointers
    (fun _ _ _ => (val_inject_lessdef _ _).mp (.lessdef_refl _))
    ((val_inject_lessdef _ _).mp (.lessdef_refl _))
    ((val_inject_list_lessdef _ _).mp hvals) heval
  exact ⟨v₂, heval₂, (val_inject_lessdef _ _).mpr hinj⟩

private theorem eval_addressing_lessdef {F V : Type u}
    {ge : Genv.T F V} {sp : Val} {addr : Addressing}
    {vl₁ vl₂ : List Val} {v₁ : Val}
    (hvals : Val.lessdef_list vl₁ vl₂)
    (heval : eval_addressing ge sp addr vl₁ = some v₁) :
    ∃ v₂, eval_addressing ge sp addr vl₂ = some v₂ ∧
      Val.lessdef v₁ v₂ := by
  obtain ⟨v₂, heval₂, hinj⟩ := eval_addressing_inj ge ge
    (fun _ _ _ => (val_inject_lessdef _ _).mp (.lessdef_refl _))
    ((val_inject_lessdef _ _).mp (.lessdef_refl _))
    ((val_inject_list_lessdef _ _).mp hvals) heval
  exact ⟨v₂, heval₂, (val_inject_lessdef _ _).mpr hinj⟩

private theorem eval_condition_lessdef {cond : Condition}
    {vl₁ vl₂ : List Val} {b : Bool} {m₁ m₂ : Mem}
    (hvals : Val.lessdef_list vl₁ vl₂) (hext : Mem.extends m₁ m₂)
    (heval : eval_condition cond vl₁ m₁ = some b) :
    eval_condition cond vl₂ m₂ = some b := by
  exact eval_condition_inj (id_valid_pointer hext) (id_weak_pointer hext)
    id_no_overflow id_different_pointers
    ((val_inject_list_lessdef _ _).mp hvals) heval

private theorem lessdef_eq_of_ne_undef {v v' : Val} (hne : v ≠ Vundef)
    (hless : Val.lessdef v v') : v = v' := by
  cases hless with
  | lessdef_refl => rfl
  | lessdef_undef => exact (hne rfl).elim

section ExpressionCorrectness

variable [BranchPredictionOracle] [ExternalCalls]
variable (prog : CminorSel.program) (tprog : RTL.program)
variable (TRANSL : match_prog prog tprog)
include TRANSL

private abbrev sourceGe := Genv.globalenv prog
private abbrev targetGe := Genv.globalenv tprog

variable (sp : Val) (e : env) (m : Mem)

/-- `RTLgenproof.transl_expr_prop`. -/
def transl_expr_prop (le : Letenv) (a : Expr) (v : Val) : Prop :=
  ∀ (tm : Mem) (cstack : List Stackframe) (f : RTL.Function)
    (map : mapping) (pr : List reg) (ns nd : node) (rd : reg)
    (rs : regset) (dst : Option Ident),
    map_wf map →
    tr_expr f.fn_code map pr a ns nd rd dst →
    match_env map e le rs → Mem.extends m tm →
    ∃ rs' tm',
      Star RTL.Step (targetGe tprog) (.State cstack f sp ns rs tm) E0
        (.State cstack f sp nd rs' tm') ∧
      match_env map (Cminor.set_optvar dst v e) le rs' ∧
      Val.lessdef v (rs' # rd) ∧
      (∀ r, r ∈ pr → rs' # r = rs # r) ∧
      Mem.extends m tm'

/-- `RTLgenproof.transl_exprlist_prop`. -/
def transl_exprlist_prop (le : Letenv) (args : ExprList)
    (values : List Val) : Prop :=
  ∀ (tm : Mem) (cstack : List Stackframe) (f : RTL.Function)
    (map : mapping) (pr : List reg) (ns nd : node) (rl : List reg)
    (rs : regset),
    map_wf map →
    tr_exprlist f.fn_code map pr args ns nd rl →
    match_env map e le rs → Mem.extends m tm →
    ∃ rs' tm',
      Star RTL.Step (targetGe tprog) (.State cstack f sp ns rs tm) E0
        (.State cstack f sp nd rs' tm') ∧
      match_env map e le rs' ∧
      Val.lessdef_list values (rs' ## rl) ∧
      (∀ r, r ∈ pr → rs' # r = rs # r) ∧
      Mem.extends m tm'

/-- `RTLgenproof.transl_condexpr_prop`. -/
def transl_condexpr_prop (le : Letenv) (cond : CondExpr)
    (value : Bool) : Prop :=
  ∀ (tm : Mem) (cstack : List Stackframe) (f : RTL.Function)
    (map : mapping) (pr : List reg) (ns ntrue nfalse : node)
    (rs : regset),
    map_wf map →
    tr_condition f.fn_code map pr cond ns ntrue nfalse →
    match_env map e le rs → Mem.extends m tm →
    ∃ rs' tm',
      Plus RTL.Step (targetGe tprog) (.State cstack f sp ns rs tm) E0
        (.State cstack f sp (if value then ntrue else nfalse) rs' tm') ∧
      match_env map e le rs' ∧
      (∀ r, r ∈ pr → rs' # r = rs # r) ∧
      Mem.extends m tm'

omit [BranchPredictionOracle] TRANSL in
/-- `RTLgenproof.transl_expr_Evar_correct`. -/
theorem transl_expr_Evar_correct {le : Letenv} {id : Ident} {v : Val}
    (henv : PTree.get id e = some v) :
    transl_expr_prop tprog sp e m le (.Evar id) v := by
  intro tm cstack f map pr ns nd rd rs dst hwf htr hmatch hext
  cases htr
  case tr_Evar r hget hmove hok =>
      have hval := match_env_find_var hmatch henv hget
      obtain ⟨rs', hexec, hres, hother⟩ :=
        tr_move_correct tprog hmove
      rcases hok with ⟨hrd, hdst⟩ | ⟨hmapok, hnotpr⟩
      · subst rd
        subst dst
        have hall : ∀ x, rs' # x = rs # x := by
          intro x
          by_cases hx : x = r
          · subst x
            exact hres
          · exact hother x hx
        refine ⟨rs', tm, hexec, ?_, ?_, ?_, hext⟩
        · exact match_env_invariant hmatch (fun x _ => hall x)
        · rw [hres]
          exact hval
        · intro x _
          exact hall x
      · refine ⟨rs', tm, hexec, ?_, ?_, ?_, hext⟩
        · apply match_env_invariant
            (match_env_update_dest hval hwf hmapok hmatch)
          intro x _
          by_cases hx : x = rd
          · subst x
            rw [Regmap.gss]
            exact hres
          · rw [Regmap.gso x rd (rs # r) rs hx]
            exact hother x hx
        · rw [hres]
          exact hval
        · intro x hx
          exact hother x (fun heq => hnotpr (heq ▸ hx))

/-- `RTLgenproof.transl_expr_Eop_correct`. -/
theorem transl_expr_Eop_correct {le : Letenv} {op : Operation}
    {args : ExprList} {values : List Val} {v : Val}
    (_hevalArgs : EvalExprList (sourceGe prog) sp e m le args values)
    (ihArgs : transl_exprlist_prop tprog sp e m le args values)
    (heval : eval_operation (sourceGe prog) sp op values m = some v) :
    transl_expr_prop tprog sp e m le (.Eop op args) v := by
  intro tm cstack f map pr ns nd rd rs dst hwf htr hmatch hext
  cases htr
  case tr_Eop n₁ rl hargs hnot hat hmap =>
    obtain ⟨rs₁, tm₁, hexec₁, hmatch₁, hregs₁, hother₁, hext₁⟩ :=
      ihArgs tm cstack f map pr ns n₁ rl rs hwf hargs hmatch hext
    obtain ⟨v', heval', hval'⟩ :=
      eval_operation_lessdef hregs₁ hext₁ heval
    have hevalTarget :
        eval_operation (targetGe tprog) sp op (rs₁ ## rl) tm₁ = some v' := by
      rw [eval_operation_preserved (sourceGe prog) (targetGe tprog)
        (symbols_preserved prog tprog TRANSL) sp op (rs₁ ## rl) tm₁]
      exact heval'
    refine ⟨rs₁ # rd <- v', tm₁, ?_, ?_, ?_, ?_, hext₁⟩
    · exact star_right RTL.Step hexec₁
        (.exec_Iop cstack f sp n₁ rs₁ tm₁ op rl rd nd v' hat hevalTarget)
        rfl
    · exact match_env_update_dest hval' hwf hmap hmatch₁
    · rw [Regmap.gss]
      exact hval'
    · intro r hr
      rw [Regmap.gso]
      · exact hother₁ r hr
      · intro heq
        subst r
        exact hnot hr

/-- `RTLgenproof.transl_expr_Eload_correct`. -/
theorem transl_expr_Eload_correct {le : Letenv} {chunk : MemoryChunk}
    {addr : Addressing} {args : ExprList} {values : List Val}
    {vaddr v : Val}
    (_hevalArgs : EvalExprList (sourceGe prog) sp e m le args values)
    (ihArgs : transl_exprlist_prop tprog sp e m le args values)
    (haddr : eval_addressing (sourceGe prog) sp addr values = some vaddr)
    (hload : Mem.loadv chunk m vaddr = some v) :
    transl_expr_prop tprog sp e m le (.Eload chunk addr args) v := by
  intro tm cstack f map pr ns nd rd rs dst hwf htr hmatch hext
  cases htr
  case tr_Eload n₁ rl hargs hnot hat hmap =>
    obtain ⟨rs₁, tm₁, hexec₁, hmatch₁, hregs₁, hother₁, hext₁⟩ :=
      ihArgs tm cstack f map pr ns n₁ rl rs hwf hargs hmatch hext
    obtain ⟨vaddr', haddr', hadd'⟩ :=
      eval_addressing_lessdef hregs₁ haddr
    obtain ⟨v', hload', hval'⟩ :=
      Mem.loadv_extends hext₁ hload hadd'
    have haddrTarget :
        eval_addressing (targetGe tprog) sp addr (rs₁ ## rl) =
          some vaddr' := by
      rw [eval_addressing_preserved (sourceGe prog) (targetGe tprog)
        (symbols_preserved prog tprog TRANSL) sp addr (rs₁ ## rl)]
      exact haddr'
    refine ⟨rs₁ # rd <- v', tm₁, ?_, ?_, ?_, ?_, hext₁⟩
    · exact star_right RTL.Step hexec₁
        (.exec_Iload cstack f sp n₁ rs₁ tm₁ chunk addr rl rd nd
          vaddr' v' hat haddrTarget hload') rfl
    · exact match_env_update_dest hval' hwf hmap hmatch₁
    · rw [Regmap.gss]
      exact hval'
    · intro r hr
      rw [Regmap.gso]
      · exact hother₁ r hr
      · intro heq
        subst r
        exact hnot hr

omit [BranchPredictionOracle] TRANSL in
/-- `RTLgenproof.transl_expr_Econdition_correct`. -/
theorem transl_expr_Econdition_correct {le : Letenv} {cond : CondExpr}
    {ifso ifnot : Expr} {choice : Bool} {v : Val}
    (_hevalCond : EvalCondExpr (sourceGe prog) sp e m le cond choice)
    (ihCond : transl_condexpr_prop tprog sp e m le cond choice)
    (_hevalBranch : EvalExpr (sourceGe prog) sp e m le
      (if choice then ifso else ifnot) v)
    (ihBranch : transl_expr_prop tprog sp e m le
      (if choice then ifso else ifnot) v) :
    transl_expr_prop tprog sp e m le (.Econdition cond ifso ifnot) v := by
  intro tm cstack f map pr ns nd rd rs dst hwf htr hmatch hext
  cases htr
  case tr_Econdition ntrue nfalse hcond htrue hfalse =>
    obtain ⟨rs₁, tm₁, hexec₁, hmatch₁, hother₁, hext₁⟩ :=
      ihCond tm cstack f map pr ns ntrue nfalse rs hwf hcond hmatch hext
    have hbranch : tr_expr f.fn_code map pr
        (if choice then ifso else ifnot)
        (if choice then ntrue else nfalse) nd rd dst := by
      cases choice <;> assumption
    obtain ⟨rs₂, tm₂, hexec₂, hmatch₂, hval₂, hother₂, hext₂⟩ :=
      ihBranch tm₁ cstack f map pr (if choice then ntrue else nfalse)
        nd rd rs₁ dst hwf hbranch hmatch₁ hext₁
    refine ⟨rs₂, tm₂, ?_, hmatch₂, hval₂, ?_, hext₂⟩
    · exact star_trans RTL.Step (plus_star RTL.Step hexec₁) hexec₂ rfl
    · intro r hr
      rw [hother₂ r hr, hother₁ r hr]

omit [BranchPredictionOracle] TRANSL in
/-- `RTLgenproof.transl_expr_Elet_correct`. -/
theorem transl_expr_Elet_correct {le : Letenv} {bound body : Expr}
    {v₁ v₂ : Val}
    (_hevalBound : EvalExpr (sourceGe prog) sp e m le bound v₁)
    (ihBound : transl_expr_prop tprog sp e m le bound v₁)
    (_hevalBody : EvalExpr (sourceGe prog) sp e m (v₁ :: le) body v₂)
    (ihBody : transl_expr_prop tprog sp e m (v₁ :: le) body v₂) :
    transl_expr_prop tprog sp e m le (.Elet bound body) v₂ := by
  intro tm cstack f map pr ns nd rd rs dst hwf htr hmatch hext
  cases htr
  case tr_Elet n₁ r hnot hbound hbody =>
    obtain ⟨rs₁, tm₁, hexec₁, hmatch₁, hval₁, hother₁, hext₁⟩ :=
      ihBound tm cstack f map pr ns n₁ r rs none hwf hbound hmatch hext
    have hwf' : map_wf (add_letvar map r) := add_letvar_wf hwf hnot
    have hmatch₁' : match_env (add_letvar map r) e (v₁ :: le) rs₁ :=
      match_env_bind_letvar hmatch₁ hval₁
    obtain ⟨rs₂, tm₂, hexec₂, hmatch₂, hval₂, hother₂, hext₂⟩ :=
      ihBody tm₁ cstack f (add_letvar map r) pr n₁ nd rd rs₁ dst
        hwf' hbody hmatch₁' hext₁
    refine ⟨rs₂, tm₂, ?_, ?_, hval₂, ?_, hext₂⟩
    · exact star_trans RTL.Step hexec₁ hexec₂ rfl
    · exact match_env_unbind_letvar hmatch₂
    · intro x hx
      rw [hother₂ x hx, hother₁ x hx]

omit [BranchPredictionOracle] TRANSL in
/-- `RTLgenproof.transl_expr_Eletvar_correct`. -/
theorem transl_expr_Eletvar_correct {le : Letenv} {idx : Nat} {v : Val}
    (hlet : le[idx]? = some v) :
    transl_expr_prop tprog sp e m le (.Eletvar idx) v := by
  intro tm cstack f map pr ns nd rd rs dst hwf htr hmatch hext
  cases htr
  case tr_Eletvar r hget hmove hok =>
    have hval := match_env_find_letvar hmatch hlet hget
    obtain ⟨rs', hexec, hres, hother⟩ := tr_move_correct tprog hmove
    rcases hok with ⟨hrd, hdst⟩ | ⟨hmapok, hnotpr⟩
    · subst rd
      subst dst
      have hall : ∀ x, rs' # x = rs # x := by
        intro x
        by_cases hx : x = r
        · subst x
          exact hres
        · exact hother x hx
      refine ⟨rs', tm, hexec, ?_, ?_, ?_, hext⟩
      · exact match_env_invariant hmatch (fun x _ => hall x)
      · rw [hres]
        exact hval
      · intro x _
        exact hall x
    · refine ⟨rs', tm, hexec, ?_, ?_, ?_, hext⟩
      · apply match_env_invariant
          (match_env_update_dest hval hwf hmapok hmatch)
        intro x _
        by_cases hx : x = rd
        · subst x
          rw [Regmap.gss]
          exact hres
        · rw [Regmap.gso x rd (rs # r) rs hx]
          exact hother x hx
      · rw [hres]
        exact hval
      · intro x hx
        exact hother x (fun heq => hnotpr (heq ▸ hx))

omit [BranchPredictionOracle] [ExternalCalls] TRANSL in
private theorem eval_builtin_args_trivial (ge : Senv.T) (rs : regset)
    (sp : Val) (m : Mem) (rl : List reg) :
    EvalBuiltinArgs ge (fun r => rs # r) sp m (rl.map .BA) (rs ## rl) := by
  induction rl with
  | nil => exact .nil
  | cons r rl ih => exact .cons (.eval_BA r) ih

/-- `RTLgenproof.transl_expr_Ebuiltin_correct`. -/
theorem transl_expr_Ebuiltin_correct {le : Letenv} {ef : ExternalFunction}
    {args : ExprList} {values : List Val} {v : Val}
    (_hevalArgs : EvalExprList (sourceGe prog) sp e m le args values)
    (ihArgs : transl_exprlist_prop tprog sp e m le args values)
    (hecall : external_call ef (Genv.to_senv (sourceGe prog))
      values m E0 v m) :
    transl_expr_prop tprog sp e m le (.Ebuiltin ef args) v := by
  intro tm cstack f map pr ns nd rd rs dst hwf htr hmatch hext
  cases htr
  case tr_Ebuiltin n₁ rl hargs hnot hat hmap =>
    obtain ⟨rs₁, tm₁, hexec₁, hmatch₁, hregs₁, hother₁, hext₁⟩ :=
      ihArgs tm cstack f map pr ns n₁ rl rs hwf hargs hmatch hext
    obtain ⟨v', tm₂, hecall', hval', hext₂, _⟩ :=
      external_call_mem_extends ef _ _ _ _ _ _ _ _ hecall hext₁ hregs₁
    have hecallTarget : external_call ef (Genv.to_senv (targetGe tprog))
        (rs₁ ## rl) tm₁ E0 v' tm₂ :=
      external_call_symbols_preserved ef _ _ _ _ _ _ _
        (senv_preserved prog tprog TRANSL) hecall'
    refine ⟨rs₁ # rd <- v', tm₂, ?_, ?_, ?_, ?_, hext₂⟩
    · exact star_right RTL.Step hexec₁
        (.exec_Ibuiltin cstack f sp n₁ rs₁ tm₁ ef (rl.map .BA) (.BR rd)
          nd (rs₁ ## rl) E0 v' tm₂ hat
          (eval_builtin_args_trivial _ rs₁ sp tm₁ rl) hecallTarget) rfl
    · exact match_env_update_dest hval' hwf hmap hmatch₁
    · rw [Regmap.gss]
      exact hval'
    · intro r hr
      rw [Regmap.gso]
      · exact hother₁ r hr
      · intro heq
        subst r
        exact hnot hr

/-- `RTLgenproof.transl_expr_Eexternal_correct`. -/
theorem transl_expr_Eexternal_correct {le : Letenv} {id : Ident}
    {sg : Signature} {args : ExprList} {b : Block}
    {ef : ExternalFunction} {values : List Val} {v : Val}
    (hsymbol : Genv.find_symbol (sourceGe prog) id = some b)
    (hfun : Genv.find_funct_ptr (sourceGe prog) b = some (.External ef))
    (hsig : ef_sig ef = sg)
    (_hevalArgs : EvalExprList (sourceGe prog) sp e m le args values)
    (ihArgs : transl_exprlist_prop tprog sp e m le args values)
    (hecall : external_call ef (Genv.to_senv (sourceGe prog))
      values m E0 v m) :
    transl_expr_prop tprog sp e m le (.Eexternal id sg args) v := by
  intro tm cstack f map pr ns nd rd rs dst hwf htr hmatch hext
  cases htr
  case tr_Eexternal n₁ rl hargs hnot hat hmap =>
    obtain ⟨rs₁, tm₁, hexec₁, hmatch₁, hregs₁, hother₁, hext₁⟩ :=
      ihArgs tm cstack f map pr ns n₁ rl rs hwf hargs hmatch hext
    obtain ⟨v', tm₂, hecall', hval', hext₂, _⟩ :=
      external_call_mem_extends ef _ _ _ _ _ _ _ _ hecall hext₁ hregs₁
    have hecallTarget : external_call ef (Genv.to_senv (targetGe tprog))
        (rs₁ ## rl) tm₁ E0 v' tm₂ :=
      external_call_symbols_preserved ef _ _ _ _ _ _ _
        (senv_preserved prog tprog TRANSL) hecall'
    obtain ⟨tf, hfindTarget, htrans⟩ :=
      function_ptr_translated prog tprog TRANSL hfun
    have htf : tf = (.External ef : RTL.fundef) := by
      simpa [RTLgen.transl_fundef, transf_partial_fundef] using htrans.symm
    subst tf
    have hfindCall :
        RTL.find_function (targetGe tprog) (.inr id) rs₁ =
          some (.External ef) := by
      simp only [RTL.find_function]
      rw [symbols_preserved prog tprog TRANSL id, hsymbol]
      exact hfindTarget
    have hsigTarget : RTL.funsig (.External ef) = sg := hsig
    let frame : Stackframe := .Stackframe rd f sp nd rs₁
    have hcall : RTL.Step (targetGe tprog)
        (.State cstack f sp n₁ rs₁ tm₁) E0
        (.Callstate (frame :: cstack) (.External ef) (rs₁ ## rl) tm₁) :=
      .exec_Icall cstack f sp n₁ rs₁ tm₁ sg (.inr id) rl rd nd
        (.External ef) hat hfindCall hsigTarget
    have hextstep : RTL.Step (targetGe tprog)
        (.Callstate (frame :: cstack) (.External ef) (rs₁ ## rl) tm₁) E0
        (.Returnstate (frame :: cstack) v' tm₂) :=
      .exec_function_external (frame :: cstack) ef (rs₁ ## rl) v' E0
        tm₁ tm₂ hecallTarget
    have hreturn : RTL.Step (targetGe tprog)
        (.Returnstate (frame :: cstack) v' tm₂)
        E0 (.State cstack f sp nd (rs₁ # rd <- v') tm₂) :=
      .exec_return rd f sp nd rs₁ cstack v' tm₂
    refine ⟨rs₁ # rd <- v', tm₂, ?_, ?_, ?_, ?_, hext₂⟩
    · exact star_trans RTL.Step hexec₁
        (star_three RTL.Step hcall hextstep hreturn rfl) rfl
    · exact match_env_update_dest hval' hwf hmap hmatch₁
    · rw [Regmap.gss]
      exact hval'
    · intro r hr
      rw [Regmap.gso]
      · exact hother₁ r hr
      · intro heq
        subst r
        exact hnot hr

omit [BranchPredictionOracle] TRANSL in
/-- `RTLgenproof.transl_exprlist_Enil_correct`. -/
theorem transl_exprlist_Enil_correct {le : Letenv} :
    transl_exprlist_prop tprog sp e m le .Enil [] := by
  intro tm cstack f map pr ns nd rl rs hwf htr hmatch hext
  cases htr
  exact ⟨rs, tm, .refl _, hmatch, .lessdef_list_nil,
    fun _ _ => rfl, hext⟩

omit [BranchPredictionOracle] TRANSL in
/-- `RTLgenproof.transl_exprlist_Econs_correct`. -/
theorem transl_exprlist_Econs_correct {le : Letenv} {head : Expr}
    {tail : ExprList} {v : Val} {values : List Val}
    (_hevalHead : EvalExpr (sourceGe prog) sp e m le head v)
    (ihHead : transl_expr_prop tprog sp e m le head v)
    (_hevalTail : EvalExprList (sourceGe prog) sp e m le tail values)
    (ihTail : transl_exprlist_prop tprog sp e m le tail values) :
    transl_exprlist_prop tprog sp e m le (.Econs head tail) (v :: values) := by
  intro tm cstack f map pr ns nd regs rs hwf htr hmatch hext
  cases htr
  case tr_Econs r rl n₁ hhead htail =>
    obtain ⟨rs₁, tm₁, hexec₁, hmatch₁, hval₁, hother₁, hext₁⟩ :=
      ihHead tm cstack f map pr ns n₁ r rs none hwf hhead hmatch hext
    obtain ⟨rs₂, tm₂, hexec₂, hmatch₂, hvals₂, hother₂, hext₂⟩ :=
      ihTail tm₁ cstack f map (r :: pr) n₁ nd rl rs₁ hwf htail
        hmatch₁ hext₁
    refine ⟨rs₂, tm₂, star_trans RTL.Step hexec₁ hexec₂ rfl,
      hmatch₂, ?_, ?_, hext₂⟩
    · exact .lessdef_list_cons
        (by
          change Val.lessdef v (rs₂ # r)
          rw [hother₂ r (List.Mem.head _)]
          exact hval₁) hvals₂
    · intro x hx
      rw [hother₂ x (List.mem_cons_of_mem r hx), hother₁ x hx]

omit [BranchPredictionOracle] TRANSL in
/-- `RTLgenproof.transl_condexpr_CEcond_correct`. -/
theorem transl_condexpr_CEcond_correct {le : Letenv} {cond : Condition}
    {args : ExprList} {values : List Val} {b : Bool}
    (_hevalArgs : EvalExprList (sourceGe prog) sp e m le args values)
    (ihArgs : transl_exprlist_prop tprog sp e m le args values)
    (heval : eval_condition cond values m = some b) :
    transl_condexpr_prop tprog sp e m le (.CEcond cond args) b := by
  intro tm cstack f map pr ns ntrue nfalse rs hwf htr hmatch hext
  cases htr
  case tr_CEcond n₁ rl hargs hat =>
    obtain ⟨rs₁, tm₁, hexec₁, hmatch₁, hregs₁, hother₁, hext₁⟩ :=
      ihArgs tm cstack f map pr ns n₁ rl rs hwf hargs hmatch hext
    have heval' : eval_condition cond (rs₁ ## rl) tm₁ = some b :=
      eval_condition_lessdef hregs₁ hext₁ heval
    refine ⟨rs₁, tm₁, ?_, hmatch₁, hother₁, hext₁⟩
    exact plus_right RTL.Step hexec₁
      (.exec_Icond cstack f sp n₁ rs₁ tm₁ cond rl ntrue nfalse b
        (if b then ntrue else nfalse) hat heval' rfl) rfl

omit [BranchPredictionOracle] TRANSL in
/-- `RTLgenproof.transl_condexpr_CEcondition_correct`. -/
theorem transl_condexpr_CEcondition_correct {le : Letenv}
    {cond ifso ifnot : CondExpr} {choice result : Bool}
    (_hevalCond : EvalCondExpr (sourceGe prog) sp e m le cond choice)
    (ihCond : transl_condexpr_prop tprog sp e m le cond choice)
    (_hevalBranch : EvalCondExpr (sourceGe prog) sp e m le
      (if choice then ifso else ifnot) result)
    (ihBranch : transl_condexpr_prop tprog sp e m le
      (if choice then ifso else ifnot) result) :
    transl_condexpr_prop tprog sp e m le
      (.CEcondition cond ifso ifnot) result := by
  intro tm cstack f map pr ns ntrue nfalse rs hwf htr hmatch hext
  cases htr
  case tr_CEcondition n₂ n₃ hcond htrue hfalse =>
    obtain ⟨rs₁, tm₁, hexec₁, hmatch₁, hother₁, hext₁⟩ :=
      ihCond tm cstack f map pr ns n₂ n₃ rs hwf hcond hmatch hext
    have hbranch : tr_condition f.fn_code map pr
        (if choice then ifso else ifnot) (if choice then n₂ else n₃)
        ntrue nfalse := by
      cases choice <;> assumption
    obtain ⟨rs₂, tm₂, hexec₂, hmatch₂, hother₂, hext₂⟩ :=
      ihBranch tm₁ cstack f map pr (if choice then n₂ else n₃)
        ntrue nfalse rs₁ hwf hbranch hmatch₁ hext₁
    refine ⟨rs₂, tm₂, plus_trans RTL.Step hexec₁ hexec₂ rfl,
      hmatch₂, ?_, hext₂⟩
    intro r hr
    rw [hother₂ r hr, hother₁ r hr]

omit [BranchPredictionOracle] TRANSL in
/-- `RTLgenproof.transl_condexpr_CElet_correct`. -/
theorem transl_condexpr_CElet_correct {le : Letenv} {bound : Expr}
    {body : CondExpr} {v : Val} {result : Bool}
    (_hevalBound : EvalExpr (sourceGe prog) sp e m le bound v)
    (ihBound : transl_expr_prop tprog sp e m le bound v)
    (_hevalBody : EvalCondExpr (sourceGe prog) sp e m (v :: le) body result)
    (ihBody : transl_condexpr_prop tprog sp e m (v :: le) body result) :
    transl_condexpr_prop tprog sp e m le (.CElet bound body) result := by
  intro tm cstack f map pr ns ntrue nfalse rs hwf htr hmatch hext
  cases htr
  case tr_CElet r n₁ hnot hbound hbody =>
    obtain ⟨rs₁, tm₁, hexec₁, hmatch₁, hval₁, hother₁, hext₁⟩ :=
      ihBound tm cstack f map pr ns n₁ r rs none hwf hbound hmatch hext
    have hwf' : map_wf (add_letvar map r) := add_letvar_wf hwf hnot
    have hmatch₁' : match_env (add_letvar map r) e (v :: le) rs₁ :=
      match_env_bind_letvar hmatch₁ hval₁
    obtain ⟨rs₂, tm₂, hexec₂, hmatch₂, hother₂, hext₂⟩ :=
      ihBody tm₁ cstack f (add_letvar map r) pr n₁ ntrue nfalse rs₁
        hwf' hbody hmatch₁' hext₁
    refine ⟨rs₂, tm₂, star_plus_trans RTL.Step hexec₁ hexec₂ rfl,
      match_env_unbind_letvar hmatch₂, ?_, hext₂⟩
    intro x hx
    rw [hother₂ x hx, hother₁ x hx]

/-- `RTLgenproof.transl_expr_correct`. -/
theorem transl_expr_correct {le : Letenv} {a : Expr} {v : Val}
    (heval : EvalExpr (sourceGe prog) sp e m le a v) :
    transl_expr_prop tprog sp e m le a v := by
  induction heval using (EvalExpr.rec
    (motive_2 := fun le args values _ =>
      transl_exprlist_prop tprog sp e m le args values)
    (motive_3 := fun le cond result _ =>
      transl_condexpr_prop tprog sp e m le cond result)) with
  | eval_Evar le id v hget =>
      exact transl_expr_Evar_correct tprog sp e m hget
  | eval_Eop le op args values v hargs hop ihargs =>
      exact transl_expr_Eop_correct prog tprog TRANSL sp e m
        hargs ihargs hop
  | eval_Eload le chunk addr args values vaddr v hargs haddr hload ihargs =>
      exact transl_expr_Eload_correct prog tprog TRANSL sp e m
        hargs ihargs haddr hload
  | eval_Econdition le cond ifso ifnot choice v hcond hbranch ihcond
      ihbranch =>
      exact transl_expr_Econdition_correct prog tprog sp e m
        hcond ihcond hbranch ihbranch
  | eval_Elet le bound body v₁ v₂ hbound hbody ihbound ihbody =>
      exact transl_expr_Elet_correct prog tprog sp e m
        hbound ihbound hbody ihbody
  | eval_Eletvar le index v hlookup =>
      exact transl_expr_Eletvar_correct tprog sp e m hlookup
  | eval_Ebuiltin le ef args values v hargs hecall ihargs =>
      exact transl_expr_Ebuiltin_correct prog tprog TRANSL sp e m
        hargs ihargs hecall
  | eval_Eexternal le id sg args b ef values v hsymbol hfun hsig hargs
      hecall ihargs =>
      exact transl_expr_Eexternal_correct prog tprog TRANSL sp e m
        hsymbol hfun hsig hargs ihargs hecall
  | eval_Enil le =>
      exact transl_exprlist_Enil_correct tprog sp e m
  | eval_Econs le head tail v values hhead htail ihhead ihtail =>
      exact transl_exprlist_Econs_correct prog tprog sp e m
        hhead ihhead htail ihtail
  | eval_CEcond le cond args values result hargs hcond ihargs =>
      exact transl_condexpr_CEcond_correct prog tprog sp e m
        hargs ihargs hcond
  | eval_CEcondition le cond ifso ifnot choice result hcond hbranch ihcond
      ihbranch =>
      exact transl_condexpr_CEcondition_correct prog tprog sp e m
        hcond ihcond hbranch ihbranch
  | eval_CElet le bound body v result hbound hbody ihbound ihbody =>
      exact transl_condexpr_CElet_correct prog tprog sp e m
        hbound ihbound hbody ihbody

/-- `RTLgenproof.transl_exprlist_correct`. -/
theorem transl_exprlist_correct {le : Letenv} {args : ExprList}
    {values : List Val}
    (heval : EvalExprList (sourceGe prog) sp e m le args values) :
    transl_exprlist_prop tprog sp e m le args values := by
  induction heval using (EvalExprList.rec
    (motive_1 := fun le a v _ => transl_expr_prop tprog sp e m le a v)
    (motive_3 := fun le cond result _ =>
      transl_condexpr_prop tprog sp e m le cond result)) with
  | eval_Evar le id v hget =>
      exact transl_expr_Evar_correct tprog sp e m hget
  | eval_Eop le op args values v hargs hop ihargs =>
      exact transl_expr_Eop_correct prog tprog TRANSL sp e m
        hargs ihargs hop
  | eval_Eload le chunk addr args values vaddr v hargs haddr hload ihargs =>
      exact transl_expr_Eload_correct prog tprog TRANSL sp e m
        hargs ihargs haddr hload
  | eval_Econdition le cond ifso ifnot choice v hcond hbranch ihcond
      ihbranch =>
      exact transl_expr_Econdition_correct prog tprog sp e m
        hcond ihcond hbranch ihbranch
  | eval_Elet le bound body v₁ v₂ hbound hbody ihbound ihbody =>
      exact transl_expr_Elet_correct prog tprog sp e m
        hbound ihbound hbody ihbody
  | eval_Eletvar le index v hlookup =>
      exact transl_expr_Eletvar_correct tprog sp e m hlookup
  | eval_Ebuiltin le ef args values v hargs hecall ihargs =>
      exact transl_expr_Ebuiltin_correct prog tprog TRANSL sp e m
        hargs ihargs hecall
  | eval_Eexternal le id sg args b ef values v hsymbol hfun hsig hargs
      hecall ihargs =>
      exact transl_expr_Eexternal_correct prog tprog TRANSL sp e m
        hsymbol hfun hsig hargs ihargs hecall
  | eval_Enil le =>
      exact transl_exprlist_Enil_correct tprog sp e m
  | eval_Econs le head tail v values hhead htail ihhead ihtail =>
      exact transl_exprlist_Econs_correct prog tprog sp e m
        hhead ihhead htail ihtail
  | eval_CEcond le cond args values result hargs hcond ihargs =>
      exact transl_condexpr_CEcond_correct prog tprog sp e m
        hargs ihargs hcond
  | eval_CEcondition le cond ifso ifnot choice result hcond hbranch ihcond
      ihbranch =>
      exact transl_condexpr_CEcondition_correct prog tprog sp e m
        hcond ihcond hbranch ihbranch
  | eval_CElet le bound body v result hbound hbody ihbound ihbody =>
      exact transl_condexpr_CElet_correct prog tprog sp e m
        hbound ihbound hbody ihbody

/-- `RTLgenproof.transl_condexpr_correct`. -/
theorem transl_condexpr_correct {le : Letenv} {cond : CondExpr}
    {result : Bool}
    (heval : EvalCondExpr (sourceGe prog) sp e m le cond result) :
    transl_condexpr_prop tprog sp e m le cond result := by
  induction heval using (EvalCondExpr.rec
    (motive_1 := fun le a v _ => transl_expr_prop tprog sp e m le a v)
    (motive_2 := fun le args values _ =>
      transl_exprlist_prop tprog sp e m le args values)) with
  | eval_Evar le id v hget =>
      exact transl_expr_Evar_correct tprog sp e m hget
  | eval_Eop le op args values v hargs hop ihargs =>
      exact transl_expr_Eop_correct prog tprog TRANSL sp e m
        hargs ihargs hop
  | eval_Eload le chunk addr args values vaddr v hargs haddr hload ihargs =>
      exact transl_expr_Eload_correct prog tprog TRANSL sp e m
        hargs ihargs haddr hload
  | eval_Econdition le cond ifso ifnot choice v hcond hbranch ihcond
      ihbranch =>
      exact transl_expr_Econdition_correct prog tprog sp e m
        hcond ihcond hbranch ihbranch
  | eval_Elet le bound body v₁ v₂ hbound hbody ihbound ihbody =>
      exact transl_expr_Elet_correct prog tprog sp e m
        hbound ihbound hbody ihbody
  | eval_Eletvar le index v hlookup =>
      exact transl_expr_Eletvar_correct tprog sp e m hlookup
  | eval_Ebuiltin le ef args values v hargs hecall ihargs =>
      exact transl_expr_Ebuiltin_correct prog tprog TRANSL sp e m
        hargs ihargs hecall
  | eval_Eexternal le id sg args b ef values v hsymbol hfun hsig hargs
      hecall ihargs =>
      exact transl_expr_Eexternal_correct prog tprog TRANSL sp e m
        hsymbol hfun hsig hargs ihargs hecall
  | eval_Enil le =>
      exact transl_exprlist_Enil_correct tprog sp e m
  | eval_Econs le head tail v values hhead htail ihhead ihtail =>
      exact transl_exprlist_Econs_correct prog tprog sp e m
        hhead ihhead htail ihtail
  | eval_CEcond le cond args values result hargs hcond ihargs =>
      exact transl_condexpr_CEcond_correct prog tprog sp e m
        hargs ihargs hcond
  | eval_CEcondition le cond ifso ifnot choice result hcond hbranch ihcond
      ihbranch =>
      exact transl_condexpr_CEcondition_correct prog tprog sp e m
        hcond ihcond hbranch ihbranch
  | eval_CElet le bound body v result hbound hbody ihbound ihbody =>
      exact transl_condexpr_CElet_correct prog tprog sp e m
        hbound ihbound hbody ihbody

end ExpressionCorrectness

section ExitExpressionCorrectness

variable [BranchPredictionOracle] [ExternalCalls]
variable (prog : CminorSel.program) (tprog : RTL.program)
variable (TRANSL : match_prog prog tprog)
include TRANSL

private abbrev exitSourceGe := Genv.globalenv prog
private abbrev exitTargetGe := Genv.globalenv tprog

variable (sp : Val) (e : env) (m : Mem)

/-- `RTLgenproof.transl_exitexpr_prop`. -/
def transl_exitexpr_prop (le : Letenv) (a : ExitExpr) (depth : Nat) : Prop :=
  ∀ (tm : Mem) (cstack : List Stackframe) (f : RTL.Function)
    (map : mapping) (ns : node) (exits : List node) (rs : regset),
    map_wf map → tr_exitexpr f.fn_code map a ns exits →
    match_env map e le rs → Mem.extends m tm →
    ∃ nd rs' tm',
      Star RTL.Step (exitTargetGe tprog) (.State cstack f sp ns rs tm) E0
        (.State cstack f sp nd rs' tm') ∧
      exits[depth]? = some nd ∧ match_env map e le rs' ∧ Mem.extends m tm'

/-- `RTLgenproof.transl_exitexpr_correct`. -/
theorem transl_exitexpr_correct {le : Letenv} {a : ExitExpr} {depth : Nat}
    (heval : EvalExitExpr (exitSourceGe prog) sp e m le a depth) :
    transl_exitexpr_prop tprog sp e m le a depth := by
  induction heval with
  | eval_XEexit le depth =>
      intro tm cstack f map ns exits rs hwf htr hmatch hext
      cases htr
      case tr_XEcond hget =>
        exact ⟨ns, rs, tm, .refl _, hget, hmatch, hext⟩
  | eval_XEjumptable le arg table n depth hevalArg hnth =>
      intro tm cstack f map ns exits rs hwf htr hmatch hext
      cases htr
      case tr_XEjumptable n₁ r table' hat harg htable =>
        obtain ⟨nd, hnth', hexit⟩ := htable (I32.unsigned n) depth hnth
        obtain ⟨rs₁, tm₁, hexec₁, hmatch₁, hval₁, _, hext₁⟩ :=
          transl_expr_correct prog tprog TRANSL sp e m hevalArg
            tm cstack f map [] ns n₁ r rs none hwf harg hmatch hext
        have hreg : rs₁ # r = .Vint n :=
          (lessdef_eq_of_ne_undef (by intro h; cases h) hval₁).symm
        refine ⟨nd, rs₁, tm₁, ?_, hexit, hmatch₁, hext₁⟩
        exact star_right RTL.Step hexec₁
          (.exec_Ijumptable cstack f sp n₁ rs₁ tm₁ r table' n nd
            hat hreg hnth') rfl
  | eval_XEcondition le cond ifso ifnot choice depth hevalCond hevalBranch
      ihBranch =>
      intro tm cstack f map ns exits rs hwf htr hmatch hext
      cases htr
      case tr_XEcondition ntrue nfalse hcond htrue hfalse =>
        obtain ⟨rs₁, tm₁, hexec₁, hmatch₁, _, hext₁⟩ :=
          transl_condexpr_correct prog tprog TRANSL sp e m hevalCond
            tm cstack f map [] ns ntrue nfalse rs hwf hcond hmatch hext
        have hbranch : tr_exitexpr f.fn_code map
            (if choice then ifso else ifnot)
            (if choice then ntrue else nfalse) exits := by
          cases choice <;> assumption
        obtain ⟨nd, rs₂, tm₂, hexec₂, hexit₂, hmatch₂, hext₂⟩ :=
          ihBranch tm₁ cstack f map (if choice then ntrue else nfalse)
            exits rs₁ hwf hbranch hmatch₁ hext₁
        exact ⟨nd, rs₂, tm₂,
          star_trans RTL.Step (plus_star RTL.Step hexec₁) hexec₂ rfl,
          hexit₂, hmatch₂, hext₂⟩
  | eval_XElet le bound body v depth hevalBound hevalBody ihBody =>
      intro tm cstack f map ns exits rs hwf htr hmatch hext
      cases htr
      case tr_XElet r n₁ hnot hbound hbody =>
        obtain ⟨rs₁, tm₁, hexec₁, hmatch₁, hval₁, _, hext₁⟩ :=
          transl_expr_correct prog tprog TRANSL sp e m hevalBound
            tm cstack f map [] ns n₁ r rs none hwf hbound hmatch hext
        have hwf' : map_wf (add_letvar map r) := add_letvar_wf hwf hnot
        have hmatch₁' : match_env (add_letvar map r) e (v :: le) rs₁ :=
          match_env_bind_letvar hmatch₁ hval₁
        obtain ⟨nd, rs₂, tm₂, hexec₂, hexit₂, hmatch₂, hext₂⟩ :=
          ihBody tm₁ cstack f (add_letvar map r) n₁ exits rs₁ hwf'
            hbody hmatch₁' hext₁
        exact ⟨nd, rs₂, tm₂, star_trans RTL.Step hexec₁ hexec₂ rfl,
          hexit₂, match_env_unbind_letvar hmatch₂, hext₂⟩

end ExitExpressionCorrectness

section BuiltinArgumentCorrectness

variable [ExternalCalls]
variable (prog : CminorSel.program) (sp : Val) (e : env) (m : Mem)

private abbrev builtinGe := Genv.globalenv prog

/-- `RTLgenproof.eval_exprlist_append`. -/
theorem eval_exprlist_append {le : Letenv} {args₁ args₂ : List Expr}
    {values₁ values₂ : List Val}
    (h₁ : EvalExprList (builtinGe prog) sp e m le
      (exprlist_of_expr_list args₁) values₁)
    (h₂ : EvalExprList (builtinGe prog) sp e m le
      (exprlist_of_expr_list args₂) values₂) :
    EvalExprList (builtinGe prog) sp e m le
      (exprlist_of_expr_list (args₁ ++ args₂)) (values₁ ++ values₂) := by
  induction args₁ generalizing values₁ with
  | nil =>
      simp only [exprlist_of_expr_list, List.foldr_nil] at h₁ ⊢
      cases h₁
      exact h₂
  | cons arg args ih =>
      simp only [exprlist_of_expr_list, List.foldr_cons,
        List.cons_append] at h₁ ⊢
      cases h₁ with
      | eval_Econs _ _ _ value values harg hargs =>
          exact .eval_Econs le arg
            (exprlist_of_expr_list (args ++ args₂)) value
            (values ++ values₂) harg (ih hargs)

/-- `RTLgenproof.invert_eval_builtin_arg`. -/
theorem invert_eval_builtin_arg {arg : BuiltinArg Expr} {v : Val}
    (heval : CminorSel.EvalBuiltinArg (builtinGe prog) sp e m arg v) :
    ∃ values,
      EvalExprList (builtinGe prog) sp e m []
        (exprlist_of_expr_list (params_of_builtin_arg arg)) values ∧
      LCC.EvalBuiltinArg (Genv.to_senv (builtinGe prog)) (fun x : Val => x)
        sp m (convert_builtin_arg arg values).1 v ∧
      ∀ tail, convert_builtin_arg arg (values ++ tail) =
        ((convert_builtin_arg arg values).1, tail) := by
  induction heval with
  | eval_BA arg v harg =>
      refine ⟨[v], ?_, ?_, ?_⟩
      · exact .eval_Econs [] arg .Enil v [] harg (.eval_Enil [])
      · exact .eval_BA v
      · intro tail
        rfl
  | eval_BA_int n =>
      exact ⟨[], .eval_Enil [], .eval_BA_int n, fun _ => rfl⟩
  | eval_BA_long n =>
      exact ⟨[], .eval_Enil [], .eval_BA_long n, fun _ => rfl⟩
  | eval_BA_float n =>
      exact ⟨[], .eval_Enil [], .eval_BA_float n, fun _ => rfl⟩
  | eval_BA_single n =>
      exact ⟨[], .eval_Enil [], .eval_BA_single n, fun _ => rfl⟩
  | eval_BA_loadstack chunk ofs v hload =>
      exact ⟨[], .eval_Enil [], .eval_BA_loadstack chunk ofs v hload,
        fun _ => rfl⟩
  | eval_BA_addrstack ofs =>
      exact ⟨[], .eval_Enil [], .eval_BA_addrstack ofs, fun _ => rfl⟩
  | eval_BA_loadglobal chunk id ofs v hload =>
      exact ⟨[], .eval_Enil [], .eval_BA_loadglobal chunk id ofs v hload,
        fun _ => rfl⟩
  | eval_BA_addrglobal id ofs =>
      exact ⟨[], .eval_Enil [], .eval_BA_addrglobal id ofs, fun _ => rfl⟩
  | eval_BA_splitlong arg₁ arg₂ v₁ v₂ h₁ h₂ =>
      refine ⟨[v₁, v₂], ?_, ?_, ?_⟩
      · exact .eval_Econs [] arg₁ (.Econs arg₂ .Enil) v₁ [v₂] h₁
          (.eval_Econs [] arg₂ .Enil v₂ [] h₂ (.eval_Enil []))
      · exact .eval_BA_splitlong (.BA v₁) (.BA v₂) v₁ v₂
          (.eval_BA v₁) (.eval_BA v₂)
      · intro tail
        rfl
  | eval_BA_addptr arg₁ arg₂ v₁ v₂ h₁ h₂ ih₁ ih₂ =>
      obtain ⟨values₁, heval₁, hbarg₁, hrest₁⟩ := ih₁
      obtain ⟨values₂, heval₂, hbarg₂, hrest₂⟩ := ih₂
      refine ⟨values₁ ++ values₂,
        eval_exprlist_append prog sp e m heval₁ heval₂, ?_, ?_⟩
      · simp only [convert_builtin_arg]
        rw [hrest₁ values₂]
        exact .eval_BA_addptr _ _ v₁ v₂ hbarg₁ hbarg₂
      · intro tail
        simp only [convert_builtin_arg, List.append_assoc]
        rw [hrest₁ (values₂ ++ tail), hrest₂ tail, hrest₁ values₂]

/-- `RTLgenproof.invert_eval_builtin_args`. -/
theorem invert_eval_builtin_args {args : List (BuiltinArg Expr)}
    {values : List Val}
    (heval : ListForall2
      (CminorSel.EvalBuiltinArg (builtinGe prog) sp e m) args values) :
    ∃ flatValues,
      EvalExprList (builtinGe prog) sp e m []
        (exprlist_of_expr_list (params_of_builtin_args args)) flatValues ∧
      EvalBuiltinArgs (Genv.to_senv (builtinGe prog)) (fun x : Val => x)
        sp m (convert_builtin_args args flatValues) values := by
  induction heval with
  | nil => exact ⟨[], .eval_Enil [], .nil⟩
  | cons harg hargs ih =>
      obtain ⟨values₁, heval₁, hbarg₁, hrest₁⟩ :=
        invert_eval_builtin_arg prog sp e m harg
      obtain ⟨values₂, heval₂, hbargs₂⟩ := ih
      refine ⟨values₁ ++ values₂, ?_, ?_⟩
      · exact eval_exprlist_append prog sp e m heval₁ heval₂
      · simp only [convert_builtin_args]
        rw [hrest₁ values₂]
        exact .cons hbarg₁ hbargs₂

omit [ExternalCalls] in
/-- `RTLgenproof.transl_eval_builtin_arg`. -/
theorem transl_eval_builtin_arg (rs : regset) {arg : BuiltinArg Expr}
    {values : List Val} {regs : List reg} {v : Val}
    (hless : Val.lessdef_list values (rs ## regs))
    (heval : LCC.EvalBuiltinArg (Genv.to_senv (builtinGe prog))
      (fun x : Val => x) sp m (convert_builtin_arg arg values).1 v) :
    ∃ v',
      LCC.EvalBuiltinArg (Genv.to_senv (builtinGe prog))
        (fun r => rs # r) sp m (convert_builtin_arg arg regs).1 v' ∧
      Val.lessdef v v' ∧
      Val.lessdef_list (convert_builtin_arg arg values).2
        (rs ## (convert_builtin_arg arg regs).2) := by
  induction arg generalizing values regs v with
  | BA arg =>
      cases values with
      | nil =>
          cases regs with
          | nil =>
              cases heval
              exact ⟨.Vint I32.zero, .eval_BA_int I32.zero,
                .lessdef_refl _, .lessdef_list_nil⟩
          | cons r regs => cases hless
      | cons value values =>
          cases regs with
          | nil => cases hless
          | cons r regs =>
              cases hless with
              | lessdef_list_cons hhead htail =>
                  cases heval
                  exact ⟨rs # r, .eval_BA r, hhead, htail⟩
  | BA_int n =>
      cases heval
      exact ⟨.Vint n, .eval_BA_int n, .lessdef_refl _, hless⟩
  | BA_long n =>
      cases heval
      exact ⟨.Vlong n, .eval_BA_long n, .lessdef_refl _, hless⟩
  | BA_float n =>
      cases heval
      exact ⟨.Vfloat n, .eval_BA_float n, .lessdef_refl _, hless⟩
  | BA_single n =>
      cases heval
      exact ⟨.Vsingle n, .eval_BA_single n, .lessdef_refl _, hless⟩
  | BA_loadstack chunk ofs =>
      cases heval with
      | eval_BA_loadstack _ _ v hload =>
          exact ⟨v, .eval_BA_loadstack chunk ofs v hload,
            .lessdef_refl _, hless⟩
  | BA_addrstack ofs =>
      cases heval
      exact ⟨Val.offset_ptr sp ofs, .eval_BA_addrstack ofs,
        .lessdef_refl _, hless⟩
  | BA_loadglobal chunk id ofs =>
      cases heval with
      | eval_BA_loadglobal _ _ _ v hload =>
          exact ⟨v, .eval_BA_loadglobal chunk id ofs v hload,
            .lessdef_refl _, hless⟩
  | BA_addrglobal id ofs =>
      cases heval
      exact ⟨Senv.symbol_address (Genv.to_senv (builtinGe prog)) id ofs,
        .eval_BA_addrglobal id ofs, .lessdef_refl _, hless⟩
  | BA_splitlong arg₁ arg₂ ih₁ ih₂ =>
      cases hs₁ : convert_builtin_arg arg₁ values with
      | mk barg₁ values₁ =>
        cases hs₂ : convert_builtin_arg arg₂ values₁ with
        | mk barg₂ values₂ =>
          cases ht₁ : convert_builtin_arg arg₁ regs with
          | mk tbarg₁ regs₁ =>
            cases ht₂ : convert_builtin_arg arg₂ regs₁ with
            | mk tbarg₂ regs₂ =>
              simp only [convert_builtin_arg, hs₁, hs₂, ht₁, ht₂] at heval ⊢
              cases heval with
              | eval_BA_splitlong _ _ v₁ v₂ heval₁ heval₂ =>
                obtain ⟨v₁', heval₁', hval₁, hrem₁⟩ :=
                  ih₁ hless (by simpa [hs₁] using heval₁)
                have hrem₁' : Val.lessdef_list values₁ (rs ## regs₁) := by
                  simpa [hs₁, ht₁] using hrem₁
                obtain ⟨v₂', heval₂', hval₂, hrem₂⟩ :=
                  ih₂ hrem₁' (by simpa [hs₂] using heval₂)
                refine ⟨Val.longofwords v₁' v₂', ?_, ?_, ?_⟩
                · exact .eval_BA_splitlong tbarg₁ tbarg₂ v₁' v₂'
                    (by simpa [ht₁] using heval₁')
                    (by simpa [ht₂] using heval₂')
                · exact Val.longofwords_lessdef v₁ v₂ v₁' v₂' hval₁ hval₂
                · simpa [hs₂, ht₂] using hrem₂
  | BA_addptr arg₁ arg₂ ih₁ ih₂ =>
      cases hs₁ : convert_builtin_arg arg₁ values with
      | mk barg₁ values₁ =>
        cases hs₂ : convert_builtin_arg arg₂ values₁ with
        | mk barg₂ values₂ =>
          cases ht₁ : convert_builtin_arg arg₁ regs with
          | mk tbarg₁ regs₁ =>
            cases ht₂ : convert_builtin_arg arg₂ regs₁ with
            | mk tbarg₂ regs₂ =>
              simp only [convert_builtin_arg, hs₁, hs₂, ht₁, ht₂] at heval ⊢
              cases heval with
              | eval_BA_addptr _ _ v₁ v₂ heval₁ heval₂ =>
                obtain ⟨v₁', heval₁', hval₁, hrem₁⟩ :=
                  ih₁ hless (by simpa [hs₁] using heval₁)
                have hrem₁' : Val.lessdef_list values₁ (rs ## regs₁) := by
                  simpa [hs₁, ht₁] using hrem₁
                obtain ⟨v₂', heval₂', hval₂, hrem₂⟩ :=
                  ih₂ hrem₁' (by simpa [hs₂] using heval₂)
                refine ⟨if Archi.ptr64 then Val.addl v₁' v₂'
                  else Val.add v₁' v₂', ?_, ?_, ?_⟩
                · exact .eval_BA_addptr tbarg₁ tbarg₂ v₁' v₂'
                    (by simpa [ht₁] using heval₁')
                    (by simpa [ht₂] using heval₂')
                · cases hptr : Archi.ptr64
                  · exact Val.add_lessdef v₁ v₁' v₂ v₂' hval₁ hval₂
                  · exact Val.addl_lessdef v₁ v₁' v₂ v₂' hval₁ hval₂
                · simpa [hs₂, ht₂] using hrem₂

omit [ExternalCalls] in
/-- `RTLgenproof.transl_eval_builtin_args`. -/
theorem transl_eval_builtin_args (rs : regset)
    {args : List (BuiltinArg Expr)} {flatValues : List Val}
    {regs : List reg} {values : List Val}
    (hless : Val.lessdef_list flatValues (rs ## regs))
    (heval : EvalBuiltinArgs (Genv.to_senv (builtinGe prog))
      (fun x : Val => x) sp m (convert_builtin_args args flatValues) values) :
    ∃ values',
      EvalBuiltinArgs (Genv.to_senv (builtinGe prog)) (fun r => rs # r)
        sp m (convert_builtin_args args regs) values' ∧
      Val.lessdef_list values values' := by
  induction args generalizing flatValues regs values with
  | nil =>
      simp only [convert_builtin_args] at heval ⊢
      cases heval
      exact ⟨[], .nil, .lessdef_list_nil⟩
  | cons arg args ih =>
      cases hs : convert_builtin_arg arg flatValues with
      | mk barg restValues =>
        simp only [convert_builtin_args, hs] at heval
        cases heval with
        | cons hevalHead hevalTail =>
          obtain ⟨v', hevalHead', hval, hremain⟩ :=
            transl_eval_builtin_arg prog sp m rs (arg := arg)
              (values := flatValues) (regs := regs) hless
              (by simpa [hs] using hevalHead)
          cases ht : convert_builtin_arg arg regs with
          | mk tbarg restRegs =>
            have hremain' :
                Val.lessdef_list restValues (rs ## restRegs) := by
              simpa [hs, ht] using hremain
            obtain ⟨values', hevalTail', hvalues'⟩ :=
              ih hremain' hevalTail
            refine ⟨v' :: values', ?_, .lessdef_list_cons hval hvalues'⟩
            simp only [convert_builtin_args, ht]
            exact .cons (by simpa [ht] using hevalHead') hevalTail'

end BuiltinArgumentCorrectness

/-! ## Measure over CminorSel states -/

/-- `RTLgenproof.size_stmt`. -/
def size_stmt : Stmt → Nat
  | .Sskip | .Sexit _ => 0
  | .Sseq first second | .Sifthenelse _ first second =>
      size_stmt first + size_stmt second + 1
  | .Sloop body | .Sblock body | .Slabel _ body => size_stmt body + 1
  | _ => 1

/-- `RTLgenproof.size_cont`. -/
def size_cont : CminorSel.Cont → Nat
  | .Kseq stmt k => size_stmt stmt + size_cont k + 1
  | .Kblock k => size_cont k + 1
  | _ => 0

/-- `RTLgenproof.measure_state`. -/
def measure_state : CminorSel.State → Nat × Nat
  | .State _ stmt k _ _ _ => (size_stmt stmt + size_cont k, size_stmt stmt)
  | _ => (0, 0)

/-- `RTLgenproof.lt_state`. -/
def lt_state (s₁ s₂ : CminorSel.State) : Prop :=
  Prod.Lex (fun x y : Nat => x < y) (fun x y : Nat => x < y)
    (measure_state s₁) (measure_state s₂)

/-- `RTLgenproof.lt_state_intro`. -/
theorem lt_state_intro {f₁ f₂ : CminorSel.Function} {s₁ s₂ : Stmt}
    {k₁ k₂ : CminorSel.Cont} {sp₁ sp₂ : Val} {e₁ e₂ : env}
    {m₁ m₂ : Mem}
    (h : size_stmt s₁ + size_cont k₁ < size_stmt s₂ + size_cont k₂ ∨
      (size_stmt s₁ + size_cont k₁ = size_stmt s₂ + size_cont k₂ ∧
        size_stmt s₁ < size_stmt s₂)) :
    lt_state (.State f₁ s₁ k₁ sp₁ e₁ m₁) (.State f₂ s₂ k₂ sp₂ e₂ m₂) := by
  unfold lt_state
  change Prod.Lex (fun x y : Nat => x < y) (fun x y : Nat => x < y)
    (size_stmt s₁ + size_cont k₁, size_stmt s₁)
    (size_stmt s₂ + size_cont k₂, size_stmt s₂)
  rcases h with hlt | ⟨heq, hlt⟩
  · exact Prod.Lex.left _ _ hlt
  · rw [heq]
    exact Prod.Lex.right _ hlt

/-- `RTLgenproof.lt_state_wf`. -/
theorem lt_state_wf : WellFounded lt_state := by
  exact InvImage.wf measure_state (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf

/-! ## Matching source and target run-time states -/

/-- `RTLgenproof.tr_fun`. -/
inductive tr_fun (tf : RTL.Function) (map : mapping)
    (f : CminorSel.Function) (gotos : labelmap) (nret : node)
    (rret : Option reg) : Prop where
  | intro (entry : node) (r : reg)
      (hresult : rret = ret_reg f.fn_sig r)
      (hbody : tr_stmt tf.fn_code map f.fn_body entry nret [] gotos nret rret)
      (hstack : tf.fn_stacksize = f.fn_stackspace) :
      tr_fun tf map f gotos nret rret

mutual
  /-- `RTLgenproof.tr_cont`. -/
  inductive tr_cont : RTL.code → mapping → CminorSel.Cont → node →
        List node → labelmap → node →
        Option reg → List Stackframe → Prop where
    | tr_Kseq (c : RTL.code) (map : mapping) (stmt : Stmt)
        (k : CminorSel.Cont) (nd : node)
        (exits : List node) (gotos : labelmap) (nret : node)
        (rret : Option reg) (stack : List Stackframe) (n : node)
        (hstmt : tr_stmt c map stmt nd n exits gotos nret rret)
        (hcont : tr_cont c map k n exits gotos nret rret stack) :
        tr_cont c map (.Kseq stmt k) nd exits gotos nret rret stack
    | tr_Kblock (c : RTL.code) (map : mapping) (k : CminorSel.Cont)
        (nd : node) (exits : List node)
        (gotos : labelmap) (nret : node) (rret : Option reg)
        (stack : List Stackframe)
        (hcont : tr_cont c map k nd exits gotos nret rret stack) :
        tr_cont c map (.Kblock k) nd (nd :: exits) gotos nret rret stack
    | tr_Kstop (c : RTL.code) (map : mapping) (gotos : labelmap)
        (nret : node) (rret : Option reg)
        (stack : List Stackframe)
        (hreturn : PTree.get nret c = some (.Ireturn rret))
        (hstacks : match_stacks .Kstop stack) :
        tr_cont c map .Kstop nret [] gotos nret rret stack
    | tr_Kcall (c : RTL.code) (map : mapping) (dst : Option Ident)
        (f : CminorSel.Function) (sp : Val) (e : env)
        (k : CminorSel.Cont) (gotos : labelmap) (nret : node)
        (rret : Option reg) (stack : List Stackframe)
        (hreturn : PTree.get nret c = some (.Ireturn rret))
        (hstacks : match_stacks (.Kcall dst f sp e k) stack) :
        tr_cont c map (.Kcall dst f sp e k) nret [] gotos nret rret stack

  /-- `RTLgenproof.match_stacks`. -/
  inductive match_stacks : CminorSel.Cont → List Stackframe → Prop where
    | stop : match_stacks .Kstop []
    | call (dst : Option Ident) (f : CminorSel.Function) (sp : Val)
        (e : env) (k : CminorSel.Cont) (r : reg) (tf : RTL.Function)
        (n : node) (rs : regset) (stack : List Stackframe) (map : mapping)
        (exits : List node) (gotos : labelmap) (nret : node)
        (rret : Option reg) (hwf : map_wf map)
        (hfun : tr_fun tf map f gotos nret rret)
        (henv : match_env map e [] rs) (hdst : reg_map_ok map r dst)
        (hcont : tr_cont tf.fn_code map k n exits gotos nret rret stack) :
        match_stacks (.Kcall dst f sp e k)
          (.Stackframe r tf sp n rs :: stack)
end

section StateMatching

variable [BranchPredictionOracle]

/-- `RTLgenproof.match_states`. -/
inductive match_states : CminorSel.State → RTL.State → Prop where
  | regular (f : CminorSel.Function) (stmt : Stmt) (k : CminorSel.Cont)
      (sp : Val) (e : env) (m tm : Mem) (stack : List Stackframe)
      (tf : RTL.Function) (ns : node) (rs : regset) (map : mapping)
      (ncont : node) (exits : List node) (gotos : labelmap) (nret : node)
      (rret : Option reg) (hwf : map_wf map)
      (hstmt : tr_stmt tf.fn_code map stmt ns ncont exits gotos nret rret)
      (hfun : tr_fun tf map f gotos nret rret)
      (hcont : tr_cont tf.fn_code map k ncont exits gotos nret rret stack)
      (henv : match_env map e [] rs) (hext : Mem.extends m tm) :
      match_states (.State f stmt k sp e m) (.State stack tf sp ns rs tm)
  | call (f : CminorSel.fundef) (args targs : List Val)
      (k : CminorSel.Cont) (m tm : Mem) (stack : List Stackframe)
      (tf : RTL.fundef) (hfun : RTLgen.transl_fundef f = .ok tf)
      (hstacks : match_stacks k stack) (hargs : Val.lessdef_list args targs)
      (hext : Mem.extends m tm) :
      match_states (.Callstate f args k m) (.Callstate stack tf targs tm)
  | ret (v tv : Val) (k : CminorSel.Cont) (m tm : Mem)
      (stack : List Stackframe) (hstacks : match_stacks k stack)
      (hval : Val.lessdef v tv) (hext : Mem.extends m tm) :
      match_states (.Returnstate v k m) (.Returnstate stack tv tm)

end StateMatching

/-- `RTLgenproof.match_stacks_call_cont`. -/
theorem match_stacks_call_cont {c : RTL.code} {map : mapping}
    {k : CminorSel.Cont} {ncont : node} {exits : List node}
    {gotos : labelmap} {nret : node} {rret : Option reg}
    {stack : List Stackframe}
    (htr : tr_cont c map k ncont exits gotos nret rret stack) :
    match_stacks (CminorSel.call_cont k) stack ∧
      PTree.get nret c = some (.Ireturn rret) := by
  refine tr_cont.rec
    (motive_1 := fun (c : RTL.code) (map : mapping) (k : CminorSel.Cont)
      (ncont : node) (exits : List node) (gotos : labelmap) (nret : node)
      (rret : Option reg) (stack : List Stackframe)
      (_h : tr_cont c map k ncont exits gotos nret rret stack) =>
      match_stacks (CminorSel.call_cont k) stack ∧
        PTree.get nret c = some (.Ireturn rret))
    (motive_2 := fun _ _ _ => True) ?_ ?_ ?_ ?_ ?_ ?_ htr
  · intros
    assumption
  · intros
    assumption
  · intros
    exact ⟨by assumption, by assumption⟩
  · intros
    exact ⟨by assumption, by assumption⟩
  · trivial
  · intros
    trivial

/-- `RTLgenproof.tr_cont_call_cont`. -/
theorem tr_cont_call_cont {c : RTL.code} {map : mapping}
    {k : CminorSel.Cont} {ncont : node} {exits : List node}
    {gotos : labelmap} {nret : node} {rret : Option reg}
    {stack : List Stackframe}
    (htr : tr_cont c map k ncont exits gotos nret rret stack) :
    tr_cont c map (CminorSel.call_cont k) nret [] gotos nret rret stack := by
  refine tr_cont.rec
    (motive_1 := fun (c : RTL.code) (map : mapping) (k : CminorSel.Cont)
      (ncont : node) (exits : List node) (gotos : labelmap) (nret : node)
      (rret : Option reg) (stack : List Stackframe)
      (_h : tr_cont c map k ncont exits gotos nret rret stack) =>
      tr_cont c map (CminorSel.call_cont k) nret [] gotos nret rret stack)
    (motive_2 := fun _ _ _ => True) ?_ ?_ ?_ ?_ ?_ ?_ htr
  · intros
    assumption
  · intros
    assumption
  · intros
    apply tr_cont.tr_Kstop <;> assumption
  · intros
    apply tr_cont.tr_Kcall <;> assumption
  · trivial
  · intros
    trivial

/-- Build the translated function continuation from its translated stack. -/
theorem tr_cont_of_match_stacks {c : RTL.code} {map : mapping}
    {k : CminorSel.Cont} {gotos : labelmap} {nret : node}
    {rret : Option reg} {stack : List Stackframe}
    (hreturn : PTree.get nret c = some (.Ireturn rret))
    (hstacks : match_stacks k stack) :
    tr_cont c map k nret [] gotos nret rret stack := by
  cases hstacks with
  | stop => exact .tr_Kstop c map gotos nret rret [] hreturn .stop
  | call dst f sp e k r tf n rs stack frameMap exits frameGotos frameRet
      frameResult hwf hfun henv hdst hcont =>
      exact .tr_Kcall c map dst f sp e k gotos nret rret
        (.Stackframe r tf sp n rs :: stack) hreturn
        (.call dst f sp e k r tf n rs stack frameMap exits frameGotos
          frameRet frameResult hwf hfun henv hdst hcont)

/-- `RTLgenproof.tr_find_label`. -/
theorem tr_find_label {c : RTL.code} {map : mapping} {lbl : Label}
    {n : node} {gotos : labelmap} {nret : node} {rret : Option reg}
    {stmt' : Stmt} {k' : CminorSel.Cont} {stack : List Stackframe}
    (hgoto : PTree.get lbl gotos = some n) {stmt : Stmt}
    {k : CminorSel.Cont} {ns₁ nd₁ : node} {exits₁ : List node}
    (hfind : CminorSel.find_label lbl stmt k = some (stmt', k'))
    (hstmt : tr_stmt c map stmt ns₁ nd₁ exits₁ gotos nret rret)
    (hcont : tr_cont c map k nd₁ exits₁ gotos nret rret stack) :
    ∃ ns₂ nd₂ exits₂,
      PTree.get n c = some (.Inop ns₂) ∧
      tr_stmt c map stmt' ns₂ nd₂ exits₂ gotos nret rret ∧
      tr_cont c map k' nd₂ exits₂ gotos nret rret stack := by
  induction stmt generalizing k ns₁ nd₁ exits₁ with
  | Sskip => simp [CminorSel.find_label] at hfind
  | Sassign => simp [CminorSel.find_label] at hfind
  | Sstore => simp [CminorSel.find_label] at hfind
  | Scall => simp [CminorSel.find_label] at hfind
  | Stailcall => simp [CminorSel.find_label] at hfind
  | Sbuiltin => simp [CminorSel.find_label] at hfind
  | Sexit => simp [CminorSel.find_label] at hfind
  | Sswitch => simp [CminorSel.find_label] at hfind
  | Sreturn => simp [CminorSel.find_label] at hfind
  | Sgoto => simp [CminorSel.find_label] at hfind
  | Sseq first second ihFirst ihSecond =>
      cases hfirst : CminorSel.find_label lbl first (.Kseq second k) with
      | none =>
          simp only [CminorSel.find_label, hfirst] at hfind
          cases hstmt with
          | tr_Sseq _ _ _ _ _ _ _ _ middle hsecond hfirstStmt =>
              exact ihSecond hfind hsecond hcont
      | some found =>
          simp only [CminorSel.find_label, hfirst] at hfind
          obtain ⟨foundStmt, foundK⟩ := found
          cases hfind
          cases hstmt with
          | tr_Sseq _ _ _ _ _ _ _ _ middle hsecond hfirstStmt =>
              exact ihFirst hfirst hfirstStmt
                (.tr_Kseq c map second k middle exits₁ gotos nret rret stack nd₁
                  hsecond hcont)
  | Sifthenelse cond ifso ifnot ihSo ihNot =>
      cases hso : CminorSel.find_label lbl ifso k with
      | none =>
          simp only [CminorSel.find_label, hso] at hfind
          cases hstmt with
          | tr_Sifthenelse _ _ _ _ _ _ _ _ _ _ _ htrue hfalse hcond =>
              exact ihNot hfind hfalse hcont
      | some found =>
          simp only [CminorSel.find_label, hso] at hfind
          obtain ⟨foundStmt, foundK⟩ := found
          cases hfind
          cases hstmt with
          | tr_Sifthenelse _ _ _ _ _ _ _ _ _ _ _ htrue hfalse hcond =>
              exact ihSo hso htrue hcont
  | Sloop body ih =>
      simp only [CminorSel.find_label] at hfind
      cases hstmt with
      | tr_Sloop _ _ _ _ _ _ _ nloop nend hbody hstart hend =>
          have hloop : tr_stmt c map (.Sloop body) nend nd₁ exits₁ gotos nret rret :=
            .tr_Sloop body nend nd₁ exits₁ gotos nret rret nloop nend
              hbody hend hend
          exact ih hfind hbody
            (.tr_Kseq c map (.Sloop body) k nend exits₁ gotos nret rret
              stack nd₁ hloop hcont)
  | Sblock body ih =>
      simp only [CminorSel.find_label] at hfind
      cases hstmt with
      | tr_Sblock _ _ _ _ _ _ _ hbody =>
          exact ih hfind hbody
            (.tr_Kblock c map k nd₁ exits₁ gotos nret rret stack hcont)
  | Slabel label body ih =>
      by_cases heq : lbl = label
      · simp only [CminorSel.find_label, heq, if_pos] at hfind
        cases hfind
        cases hstmt with
        | tr_Slabel _ _ _ _ _ _ _ _ target hlabel hat hbody =>
            have htarget : target = n := by
              apply Option.some.inj
              calc
                some target = PTree.get label gotos := hlabel.symm
                _ = PTree.get lbl gotos := by rw [← heq]
                _ = some n := hgoto
            subst target
            exact ⟨ns₁, nd₁, exits₁, hat, hbody, hcont⟩
      · simp only [CminorSel.find_label, heq] at hfind
        cases hstmt with
        | tr_Slabel _ _ _ _ _ _ _ _ target hlabel hat hbody =>
            exact ih hfind hbody hcont

section SemanticPreservation

variable [BranchPredictionOracle] [ExternalCalls]
variable (prog : CminorSel.program) (tprog : RTL.program)
variable (TRANSL : match_prog prog tprog)
include TRANSL

private abbrev simGe := Genv.globalenv prog
private abbrev simTge := Genv.globalenv tprog

/-- `RTLgenproof.transl_step_correct`. -/
theorem transl_step_correct {s₁ : CminorSel.State} {t : Trace}
    {s₂ : CminorSel.State} (hstep : CminorSel.Step (simGe prog) s₁ t s₂)
    {r₁ : RTL.State} (hmatch : match_states s₁ r₁) :
    ∃ r₂,
      (Plus RTL.Step (simTge tprog) r₁ t r₂ ∨
        (Star RTL.Step (simTge tprog) r₁ t r₂ ∧ lt_state s₂ s₁)) ∧
      match_states s₂ r₂ := by
  cases hstep <;> cases hmatch
  case step_skip_seq.regular f stmt k sp e m tm stack tf ns rs map ncont
      exits gotos nret rret hwf hfun hstmt hcont henv hext =>
    cases hstmt
    cases hcont
    case tr_Kseq middle hsecond hrest =>
      refine ⟨.State stack tf sp ns rs tm,
        Or.inr ⟨.refl _, ?_⟩, ?_⟩
      · apply lt_state_intro
        simp [size_stmt, size_cont]
      · exact .regular f stmt k sp e m tm stack tf ns rs map middle exits
          gotos nret rret hwf hsecond hfun hrest henv hext
  case step_skip_block.regular f k sp e m tm stack tf ns rs map ncont exits
      gotos nret rret hwf hfun hstmt hcont henv hext =>
    cases hstmt
    cases hcont
    case tr_Kblock innerExits hrest =>
      refine ⟨.State stack tf sp ns rs tm,
        Or.inr ⟨.refl _, ?_⟩, ?_⟩
      · apply lt_state_intro
        simp [size_stmt, size_cont]
      · exact .regular f .Sskip k sp e m tm stack tf ns rs map ns innerExits
          gotos nret rret hwf (.tr_Sskip ns innerExits gotos nret rret)
          hfun hrest henv hext
  case step_skip_call.regular f k stackBlock e m m' hcall hfree tm stack tf
      ns rs map ncont exits gotos nret rret hwf hfun hstmt hcont henv hext =>
    cases hstmt
    have hstack : tf.fn_stacksize = f.fn_stackspace := by
      cases hfun
      assumption
    obtain ⟨tm', hfree', hext'⟩ := Mem.free_parallel_extends hext hfree
    have hfree'' : Mem.free tm stackBlock 0 tf.fn_stacksize = some tm' := by
      rw [hstack]
      exact hfree'
    cases hcont
    case tr_Kseq => simp [CminorSel.is_call_cont] at hcall
    case tr_Kblock => simp [CminorSel.is_call_cont] at hcall
    case tr_Kstop hreturn hstacks =>
      let tv := regmap_optget rret .Vundef rs
      refine ⟨.Returnstate stack tv tm', Or.inl (plus_one RTL.Step ?_), ?_⟩
      · exact .exec_Ireturn stack tf stackBlock ns rs tm rret tm'
          hreturn hfree''
      · exact .ret .Vundef tv .Kstop m' tm' stack hstacks
          (.lessdef_undef tv) hext'
    case tr_Kcall dst caller callerSp callerEnv callerK hreturn hstacks =>
      let tv := regmap_optget rret .Vundef rs
      refine ⟨.Returnstate stack tv tm', Or.inl (plus_one RTL.Step ?_), ?_⟩
      · exact .exec_Ireturn stack tf stackBlock ns rs tm rret tm'
          hreturn hfree''
      · exact .ret .Vundef tv (.Kcall dst caller callerSp callerEnv callerK)
          m' tm' stack hstacks (.lessdef_undef tv) hext'
  case step_assign.regular f id rhs k sp e m v heval tm stack tf ns rs map
      ncont exits gotos nret rret hwf hfun hstmt hcont henv hext =>
    cases hstmt
    case tr_Sassign r hget hrhs =>
      obtain ⟨rs', tm', hexec, henv', hval, hother, hext'⟩ :=
        transl_expr_correct prog tprog TRANSL sp e m heval tm stack tf map []
          ns ncont r rs (some id) hwf hrhs henv hext
      refine ⟨.State stack tf sp ncont rs' tm',
        Or.inr ⟨hexec, ?_⟩, ?_⟩
      · apply lt_state_intro
        simp [size_stmt]
      · exact .regular f .Sskip k sp (PTree.set id v e) m tm' stack tf
          ncont rs' map ncont exits gotos nret rret hwf
          (.tr_Sskip ncont exits gotos nret rret) hfun hcont
          (by simpa [Cminor.set_optvar] using henv') hext'
  case step_store.regular f chunk addr args rhs k sp e m values v vaddr m'
      hargs hrhs haddr hstore tm stack tf ns rs map ncont exits gotos nret
      rret hwf hfun hstmt hcont henv hext =>
    cases hstmt
    case tr_Sstore src n₁ rl n₂ htrArgs htrRhs hat =>
      obtain ⟨rs₁, tm₁, hexec₁, henv₁, hvalues, hother₁, hext₁⟩ :=
        transl_exprlist_correct prog tprog TRANSL sp e m hargs tm stack tf
          map [] ns n₁ rl rs hwf htrRhs henv hext
      obtain ⟨rs₂, tm₂, hexec₂, henv₂, hval, hother₂, hext₂⟩ :=
        transl_expr_correct prog tprog TRANSL sp e m hrhs tm₁ stack tf map
          rl n₁ n₂ src rs₁ none hwf htrArgs henv₁ hext₁
      have hregs : rs₂ ## rl = rs₁ ## rl := by
        apply List.map_congr_left
        intro r hr
        exact hother₂ r hr
      have hvalues' : Val.lessdef_list values (rs₂ ## rl) := by
        rw [hregs]
        exact hvalues
      obtain ⟨vaddr', haddr', hadd⟩ :=
        eval_addressing_lessdef hvalues' haddr
      obtain ⟨tm₃, hstore', hext₃⟩ :=
        Mem.storev_extends hext₂ hstore hadd hval
      have haddr'' : eval_addressing (simTge tprog) sp addr (rs₂ ## rl) =
          some vaddr' := by
        rw [eval_addressing_preserved (simGe prog) (simTge tprog)
          (symbols_preserved prog tprog TRANSL)]
        exact haddr'
      have hexec : Plus RTL.Step (simTge tprog)
          (.State stack tf sp ns rs tm) E0
          (.State stack tf sp ncont rs₂ tm₃) :=
        plus_right RTL.Step (star_trans RTL.Step hexec₁ hexec₂ rfl)
          (.exec_Istore stack tf sp n₂ rs₂ tm₂ chunk addr rl src ncont
            vaddr' tm₃ hat haddr'' hstore') rfl
      refine ⟨.State stack tf sp ncont rs₂ tm₃, Or.inl hexec, ?_⟩
      exact .regular f .Sskip k sp e m' tm₃ stack tf ncont rs₂ map ncont
        exits gotos nret rret hwf (.tr_Sskip ncont exits gotos nret rret)
        hfun hcont (by simpa [Cminor.set_optvar] using henv₂) hext₃
  case step_call.regular f dst sg fn args k sp e m vf vargs fd hfn hargs hfind
      hsig tm stack tf ns rs map ncont exits gotos nret rret hwf hfun hstmt
      hcont henv hext =>
    cases fn with
    | inl fn =>
        cases hfn with
        | eval_eos_e =>
          rename_i hevalFn
          cases hstmt
          case tr_Scall =>
            rename_i dstReg n₁ rfn n₂ rargs htrFn htrArgs hat hdst
            obtain ⟨rs₁, tm₁, hexec₁, henv₁, hvf, hother₁, hext₁⟩ :=
              transl_expr_correct prog tprog TRANSL sp e m hevalFn tm stack
                tf map [] ns n₁ rfn rs none hwf hat henv hext
            obtain ⟨rs₂, tm₂, hexec₂, henv₂, hvargs, hother₂, hext₂⟩ :=
              transl_exprlist_correct prog tprog TRANSL sp e m hargs tm₁
                stack tf map [rfn] n₁ n₂ rargs rs₁ hwf htrArgs henv₁ hext₁
            obtain ⟨tfd, hfindTarget, htrans⟩ :=
              functions_translated prog tprog TRANSL hfind
            have hvfNe : vf ≠ .Vundef := by
              intro heq
              subst vf
              simp [Genv.find_funct] at hfind
            have hvfEq : vf = rs₁ # rfn :=
              lessdef_eq_of_ne_undef hvfNe hvf
            have hrfn : rs₂ # rfn = vf := by
              rw [hother₂ rfn (List.Mem.head _)]
              exact hvfEq.symm
            have hfindCall : RTL.find_function (simTge tprog) (.inl rfn) rs₂ =
                some tfd := by
              simp only [RTL.find_function, hrfn]
              exact hfindTarget
            have hsigTarget : RTL.funsig tfd = sg :=
              (sig_transl_function htrans).trans hsig
            let frame : Stackframe := .Stackframe dstReg tf sp ncont rs₂
            have hstepTarget : RTL.Step (simTge tprog)
                (.State stack tf sp n₂ rs₂ tm₂) E0
                (.Callstate (frame :: stack) tfd (rs₂ ## rargs) tm₂) :=
              .exec_Icall stack tf sp n₂ rs₂ tm₂ sg (.inl rfn) rargs
                dstReg ncont tfd hdst hfindCall hsigTarget
            have hexec : Plus RTL.Step (simTge tprog)
                (.State stack tf sp ns rs tm) E0
                (.Callstate (frame :: stack) tfd (rs₂ ## rargs) tm₂) :=
              plus_right RTL.Step (star_trans RTL.Step hexec₁ hexec₂ rfl)
                hstepTarget rfl
            have hstacks : match_stacks (.Kcall dst f sp e k)
                (frame :: stack) :=
              .call dst f sp e k dstReg tf ncont rs₂ stack map exits gotos
                nret rret hwf hfun henv₂ htrFn hcont
            exact ⟨.Callstate (frame :: stack) tfd (rs₂ ## rargs) tm₂,
              Or.inl hexec,
              .call fd vargs (rs₂ ## rargs) (.Kcall dst f sp e k) m tm₂
                (frame :: stack) tfd htrans hstacks hvargs hext₂⟩
    | inr id =>
        cases hfn with
        | eval_eos_s =>
          rename_i block hsymbol
          cases hstmt
          case tr_Scall_imm =>
            rename_i dstReg n₂ rargs htrArgs hat hdst
            obtain ⟨rs₂, tm₂, hexecArgs, henv₂, hvargs, hother, hext₂⟩ :=
              transl_exprlist_correct prog tprog TRANSL sp e m hargs tm
                stack tf map [] ns n₂ rargs rs hwf hat henv hext
            obtain ⟨tfd, hfindTarget, htrans⟩ :=
              functions_translated prog tprog TRANSL hfind
            have hfindCall : RTL.find_function (simTge tprog) (.inr id) rs₂ =
                some tfd := by
              simp only [RTL.find_function]
              rw [symbols_preserved prog tprog TRANSL id, hsymbol]
              simpa using hfindTarget
            have hsigTarget : RTL.funsig tfd = sg :=
              (sig_transl_function htrans).trans hsig
            let frame : Stackframe := .Stackframe dstReg tf sp ncont rs₂
            have hstepTarget : RTL.Step (simTge tprog)
                (.State stack tf sp n₂ rs₂ tm₂) E0
                (.Callstate (frame :: stack) tfd (rs₂ ## rargs) tm₂) :=
              .exec_Icall stack tf sp n₂ rs₂ tm₂ sg (.inr id) rargs
                dstReg ncont tfd hdst hfindCall hsigTarget
            have hexec : Plus RTL.Step (simTge tprog)
                (.State stack tf sp ns rs tm) E0
                (.Callstate (frame :: stack) tfd (rs₂ ## rargs) tm₂) :=
              plus_right RTL.Step hexecArgs hstepTarget rfl
            have hstacks : match_stacks (.Kcall dst f sp e k)
                (frame :: stack) :=
              .call dst f sp e k dstReg tf ncont rs₂ stack map exits gotos
                nret rret hwf hfun henv₂ htrArgs hcont
            exact ⟨.Callstate (frame :: stack) tfd (rs₂ ## rargs) tm₂,
              Or.inl hexec,
              .call fd vargs (rs₂ ## rargs) (.Kcall dst f sp e k) m tm₂
                (frame :: stack) tfd htrans hstacks hvargs hext₂⟩
  case step_tailcall.regular f sg fn args k stackBlock e m vf vargs fd m'
      hfn hargs hfind hsig hfree tm stack tf ns rs map ncont exits gotos nret
      rret hwf hfun hstmt hcont henv hext =>
    obtain ⟨hstacks, hreturn⟩ := match_stacks_call_cont hcont
    have hstack : tf.fn_stacksize = f.fn_stackspace := by
      cases hfun
      assumption
    cases fn with
    | inl fn =>
        cases hfn with
        | eval_eos_e =>
          rename_i hevalFn
          cases hstmt
          case tr_Stailcall =>
            rename_i n₁ rfn n₂ rargs htrFn htrArgs hat
            obtain ⟨rs₁, tm₁, hexec₁, henv₁, hvf, hother₁, hext₁⟩ :=
              transl_expr_correct prog tprog TRANSL
                (.Vptr stackBlock POfs.zero) e m hevalFn tm stack tf map []
                ns n₁ rfn rs none hwf hat henv hext
            obtain ⟨rs₂, tm₂, hexec₂, henv₂, hvargs, hother₂, hext₂⟩ :=
              transl_exprlist_correct prog tprog TRANSL
                (.Vptr stackBlock POfs.zero) e m hargs tm₁ stack tf map [rfn]
                n₁ n₂ rargs rs₁ hwf htrArgs henv₁ hext₁
            obtain ⟨tfd, hfindTarget, htrans⟩ :=
              functions_translated prog tprog TRANSL hfind
            have hvfNe : vf ≠ .Vundef := by
              intro heq
              subst vf
              simp [Genv.find_funct] at hfind
            have hvfEq : vf = rs₁ # rfn :=
              lessdef_eq_of_ne_undef hvfNe hvf
            have hrfn : rs₂ # rfn = vf := by
              rw [hother₂ rfn (List.Mem.head _)]
              exact hvfEq.symm
            have hfindCall : RTL.find_function (simTge tprog) (.inl rfn) rs₂ =
                some tfd := by
              simp only [RTL.find_function, hrfn]
              exact hfindTarget
            have hsigTarget : RTL.funsig tfd = sg :=
              (sig_transl_function htrans).trans hsig
            obtain ⟨tm₃, hfree', hext₃⟩ :=
              Mem.free_parallel_extends hext₂ hfree
            have hfree'' : Mem.free tm₂ stackBlock 0 tf.fn_stacksize =
                some tm₃ := by
              rw [hstack]
              exact hfree'
            have hstepTarget : RTL.Step (simTge tprog)
                (.State stack tf (.Vptr stackBlock POfs.zero) n₂ rs₂ tm₂) E0
                (.Callstate stack tfd (rs₂ ## rargs) tm₃) :=
              .exec_Itailcall stack tf stackBlock n₂ rs₂ tm₂ sg (.inl rfn)
                rargs tfd tm₃ htrFn hfindCall hsigTarget hfree''
            have hexec : Plus RTL.Step (simTge tprog)
                (.State stack tf (.Vptr stackBlock POfs.zero) ns rs tm) E0
                (.Callstate stack tfd (rs₂ ## rargs) tm₃) :=
              plus_right RTL.Step (star_trans RTL.Step hexec₁ hexec₂ rfl)
                hstepTarget rfl
            exact ⟨.Callstate stack tfd (rs₂ ## rargs) tm₃, Or.inl hexec,
              .call fd vargs (rs₂ ## rargs) (CminorSel.call_cont k) m' tm₃
                stack tfd htrans hstacks hvargs hext₃⟩
    | inr id =>
        cases hfn with
        | eval_eos_s =>
          rename_i block hsymbol
          cases hstmt
          case tr_Stailcall_imm =>
            rename_i n₂ rargs htrArgs hat
            obtain ⟨rs₂, tm₂, hexecArgs, henv₂, hvargs, hother, hext₂⟩ :=
              transl_exprlist_correct prog tprog TRANSL
                (.Vptr stackBlock POfs.zero) e m hargs tm stack tf map [] ns
                n₂ rargs rs hwf hat henv hext
            obtain ⟨tfd, hfindTarget, htrans⟩ :=
              functions_translated prog tprog TRANSL hfind
            have hfindCall : RTL.find_function (simTge tprog) (.inr id) rs₂ =
                some tfd := by
              simp only [RTL.find_function]
              rw [symbols_preserved prog tprog TRANSL id, hsymbol]
              simpa using hfindTarget
            have hsigTarget : RTL.funsig tfd = sg :=
              (sig_transl_function htrans).trans hsig
            obtain ⟨tm₃, hfree', hext₃⟩ :=
              Mem.free_parallel_extends hext₂ hfree
            have hfree'' : Mem.free tm₂ stackBlock 0 tf.fn_stacksize =
                some tm₃ := by
              rw [hstack]
              exact hfree'
            have hstepTarget : RTL.Step (simTge tprog)
                (.State stack tf (.Vptr stackBlock POfs.zero) n₂ rs₂ tm₂) E0
                (.Callstate stack tfd (rs₂ ## rargs) tm₃) :=
              .exec_Itailcall stack tf stackBlock n₂ rs₂ tm₂ sg (.inr id)
                rargs tfd tm₃ htrArgs hfindCall hsigTarget hfree''
            have hexec : Plus RTL.Step (simTge tprog)
                (.State stack tf (.Vptr stackBlock POfs.zero) ns rs tm) E0
                (.Callstate stack tfd (rs₂ ## rargs) tm₃) :=
              plus_right RTL.Step hexecArgs hstepTarget rfl
            exact ⟨.Callstate stack tfd (rs₂ ## rargs) tm₃, Or.inl hexec,
              .call fd vargs (rs₂ ## rargs) (CminorSel.call_cont k) m' tm₃
                stack tfd htrans hstacks hvargs hext₃⟩
  case step_builtin.regular t f result ef args k sp e m values v m' hargs
      hecall tm stack tf ns rs map ncont exits gotos nret rret hwf hfun hstmt
      hcont henv hext =>
    cases hstmt
    case tr_Sbuiltin =>
      rename_i tresult n₁ rargs htrArgs hat hresult
      obtain ⟨flatValues, hevalFlat, hbargs⟩ :=
        invert_eval_builtin_args prog sp e m hargs
      obtain ⟨rs₁, tm₁, hexecArgs, henv₁, hflat, hother, hext₁⟩ :=
        transl_exprlist_correct prog tprog TRANSL sp e m hevalFlat tm stack
          tf map [] ns n₁ rargs rs hwf hat henv hext
      obtain ⟨values₁, hbargs₁, hvalues₁⟩ :=
        transl_eval_builtin_args prog sp m rs₁ hflat hbargs
      obtain ⟨values₂, hbargs₂, hvalues₂⟩ :=
        eval_builtin_args_lessdef (fun _ => .lessdef_refl _) hext₁ hbargs₁
      have hvalues : Val.lessdef_list values values₂ :=
        Val.lessdef_list_trans values values₁ hvalues₁ values₂ hvalues₂
      obtain ⟨tv, tm₂, hecall', hval, hext₂, hunchanged⟩ :=
        external_call_mem_extends ef (Genv.to_senv (simGe prog)) values m t v
          m' tm₁ values₂ hecall hext₁ hvalues
      have hbargsTarget : EvalBuiltinArgs (Genv.to_senv (simTge tprog))
          (fun r => rs₁ # r) sp tm₁ (convert_builtin_args args rargs)
          values₂ :=
        eval_builtin_args_preserved (symbols_preserved prog tprog TRANSL)
          hbargs₂
      have hecallTarget : external_call ef (Genv.to_senv (simTge tprog))
          values₂ tm₁ t tv tm₂ :=
        external_call_symbols_preserved ef _ _ _ _ _ _ _
          (senv_preserved prog tprog TRANSL) hecall'
      let rs₂ := regmap_setres tresult tv rs₁
      have hstepTarget : RTL.Step (simTge tprog)
          (.State stack tf sp n₁ rs₁ tm₁) t
          (.State stack tf sp ncont rs₂ tm₂) :=
        .exec_Ibuiltin stack tf sp n₁ rs₁ tm₁ ef
          (convert_builtin_args args rargs) tresult ncont values₂ t tv tm₂
          hresult hbargsTarget hecallTarget
      have hexec : Plus RTL.Step (simTge tprog)
          (.State stack tf sp ns rs tm) t
          (.State stack tf sp ncont rs₂ tm₂) :=
        plus_right RTL.Step hexecArgs hstepTarget (by simp)
      refine ⟨.State stack tf sp ncont rs₂ tm₂, Or.inl hexec, ?_⟩
      exact .regular f .Sskip k sp (set_builtin_res result v e) m' tm₂
        stack tf ncont rs₂ map ncont exits gotos nret rret hwf
        (.tr_Sskip ncont exits gotos nret rret) hfun hcont
        (match_env_update_res hval hwf htrArgs henv₁) hext₂
  case step_seq.regular f first second k sp e m tm stack tf ns rs map ncont
      exits gotos nret rret hwf hfun hstmt hcont henv hext =>
    cases hstmt
    case tr_Sseq middle hsecond hfirst =>
      refine ⟨.State stack tf sp ns rs tm, Or.inr ⟨.refl _, ?_⟩, ?_⟩
      · apply lt_state_intro
        simp [size_stmt, size_cont]
        omega
      · exact .regular f first (.Kseq second k) sp e m tm stack tf ns rs map
          middle exits gotos nret rret hwf hsecond hfun
          (.tr_Kseq tf.fn_code map second k middle exits gotos nret rret
            stack ncont hfirst hcont) henv hext
  case step_ifthenelse.regular f cond ifso ifnot k sp e m choice heval tm
      stack tf ns rs map ncont exits gotos nret rret hwf hfun hstmt hcont
      henv hext =>
    cases hstmt
    case tr_Sifthenelse ntrue nfalse htrue hfalse hcond =>
      obtain ⟨rs', tm', hexec, henv', hother, hext'⟩ :=
        transl_condexpr_correct prog tprog TRANSL sp e m heval tm stack tf
          map [] ns ntrue nfalse rs hwf htrue henv hext
      cases choice with
      | false =>
          exact ⟨.State stack tf sp nfalse rs' tm', Or.inl hexec,
            .regular f ifnot k sp e m tm' stack tf nfalse rs' map ncont
              exits gotos nret rret hwf hcond hfun hcont henv' hext'⟩
      | true =>
          exact ⟨.State stack tf sp ntrue rs' tm', Or.inl hexec,
            .regular f ifso k sp e m tm' stack tf ntrue rs' map ncont
              exits gotos nret rret hwf hfalse hfun hcont henv' hext'⟩
  case step_loop.regular f body k sp e m tm stack tf ns rs map ncont exits
      gotos nret rret hwf hfun hstmt hcont henv hext =>
    cases hstmt
    case tr_Sloop nloop nend hbody hstart hend =>
      have hloop : tr_stmt tf.fn_code map (.Sloop body) nend ncont exits
          gotos nret rret :=
        .tr_Sloop body nend ncont exits gotos nret rret nloop nend hend
          hbody hbody
      have hcont' : tr_cont tf.fn_code map (.Kseq (.Sloop body) k) nend
          exits gotos nret rret stack :=
        .tr_Kseq tf.fn_code map (.Sloop body) k nend exits gotos nret rret
          stack ncont hloop hcont
      refine ⟨.State stack tf sp nloop rs tm,
        Or.inl (plus_one RTL.Step ?_), ?_⟩
      · exact .exec_Inop stack tf sp ns rs tm nloop hstart
      · exact .regular f body (.Kseq (.Sloop body) k) sp e m tm stack tf
          nloop rs map nend exits gotos nret rret hwf hend hfun hcont'
          henv hext
  case step_block.regular f body k sp e m tm stack tf ns rs map ncont exits
      gotos nret rret hwf hfun hstmt hcont henv hext =>
    cases hstmt
    case tr_Sblock hbody =>
      refine ⟨.State stack tf sp ns rs tm, Or.inr ⟨.refl _, ?_⟩, ?_⟩
      · apply lt_state_intro
        simp [size_stmt, size_cont]
        omega
      · exact .regular f body (.Kblock k) sp e m tm stack tf ns rs map
          ncont (ncont :: exits) gotos nret rret hwf hbody hfun
          (.tr_Kblock tf.fn_code map k ncont exits gotos nret rret stack
            hcont) henv hext
  case step_exit_seq.regular f depth stmt k sp e m tm stack tf ns rs map
      ncont exits gotos nret rret hwf hfun hstmt hcont henv hext =>
    cases hstmt
    case tr_Sexit hget =>
      cases hcont
      case tr_Kseq middle hnext hrest =>
        refine ⟨.State stack tf sp ns rs tm, Or.inr ⟨.refl _, ?_⟩, ?_⟩
        · apply lt_state_intro
          simp [size_stmt, size_cont]
          omega
        · exact .regular f (.Sexit depth) k sp e m tm stack tf ns rs map
            middle exits gotos nret rret hwf
            (.tr_Sexit depth ns middle exits gotos nret rret hget) hfun
            hrest henv hext
  case step_exit_block_0.regular f k sp e m tm stack tf ns rs map ncont
      exits gotos nret rret hwf hfun hstmt hcont henv hext =>
    cases hstmt
    case tr_Sexit hget =>
      cases hcont
      case tr_Kblock innerExits hrest =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
        subst ns
        refine ⟨.State stack tf sp ncont rs tm,
          Or.inr ⟨.refl _, ?_⟩, ?_⟩
        · apply lt_state_intro
          simp [size_stmt, size_cont]
        · exact .regular f .Sskip k sp e m tm stack tf ncont rs map ncont
            innerExits gotos nret rret hwf
            (.tr_Sskip ncont innerExits gotos nret rret) hfun hrest henv hext
  case step_exit_block_succ.regular f depth k sp e m tm stack tf ns rs map
      ncont exits gotos nret rret hwf hfun hstmt hcont henv hext =>
    cases hstmt
    case tr_Sexit hget =>
      cases hcont
      case tr_Kblock innerExits hrest =>
        simp only [List.getElem?_cons_succ] at hget
        refine ⟨.State stack tf sp ns rs tm,
          Or.inr ⟨.refl _, ?_⟩, ?_⟩
        · apply lt_state_intro
          simp [size_stmt, size_cont]
        · exact .regular f (.Sexit depth) k sp e m tm stack tf ns rs map
            ncont innerExits gotos nret rret hwf
            (.tr_Sexit depth ns ncont innerExits gotos nret rret hget) hfun
            hrest henv hext
  case step_switch.regular f arg k sp e m depth heval tm stack tf ns rs map
      ncont exits gotos nret rret hwf hfun hstmt hcont henv hext =>
    cases hstmt
    case tr_Sswitch harg =>
      obtain ⟨nd, rs', tm', hexec, hget, henv', hext'⟩ :=
        transl_exitexpr_correct prog tprog TRANSL sp e m heval tm stack tf
          map ns exits rs hwf harg henv hext
      refine ⟨.State stack tf sp nd rs' tm', Or.inr ⟨hexec, ?_⟩, ?_⟩
      · apply lt_state_intro
        simp [size_stmt]
      · exact .regular f (.Sexit depth) k sp e m tm' stack tf nd rs' map
          ncont exits gotos nret rret hwf
          (.tr_Sexit depth nd ncont exits gotos nret rret hget) hfun hcont
          henv' hext'
  case step_return_0.regular f k stackBlock e m m' hfree tm stack tf ns rs
      map ncont exits gotos nret rret hwf hfun hstmt hcont henv hext =>
    cases hstmt
    obtain ⟨hstacks, hreturn⟩ := match_stacks_call_cont hcont
    have hstack : tf.fn_stacksize = f.fn_stackspace := by
      cases hfun
      assumption
    obtain ⟨tm', hfree', hext'⟩ := Mem.free_parallel_extends hext hfree
    have hfree'' : Mem.free tm stackBlock 0 tf.fn_stacksize = some tm' := by
      rw [hstack]
      exact hfree'
    let tv := regmap_optget rret .Vundef rs
    refine ⟨.Returnstate stack tv tm', Or.inl (plus_one RTL.Step ?_), ?_⟩
    · exact .exec_Ireturn stack tf stackBlock ns rs tm rret tm'
        hreturn hfree''
    · exact .ret .Vundef tv (CminorSel.call_cont k) m' tm' stack hstacks
        (.lessdef_undef tv) hext'
  case step_return_1.regular f arg k stackBlock e m v m' heval hfree tm stack
      tf ns rs map ncont exits gotos nret rret hwf hfun hstmt hcont henv
      hext =>
    cases hstmt
    case tr_Sreturn_some resultReg harg =>
      obtain ⟨rs', tm₁, hexecExpr, henv', hval, hother, hext₁⟩ :=
        transl_expr_correct prog tprog TRANSL (.Vptr stackBlock POfs.zero) e
          m heval tm stack tf map [] ns nret resultReg rs none hwf harg henv
          hext
      obtain ⟨hstacks, hreturn⟩ := match_stacks_call_cont hcont
      have hstack : tf.fn_stacksize = f.fn_stackspace := by
        cases hfun
        assumption
      obtain ⟨tm₂, hfree', hext₂⟩ :=
        Mem.free_parallel_extends hext₁ hfree
      have hfree'' : Mem.free tm₁ stackBlock 0 tf.fn_stacksize = some tm₂ := by
        rw [hstack]
        exact hfree'
      have hstepTarget : RTL.Step (simTge tprog)
          (.State stack tf (.Vptr stackBlock POfs.zero) nret rs' tm₁) E0
          (.Returnstate stack (rs' # resultReg) tm₂) := by
        simpa [regmap_optget] using
          (RTL.Step.exec_Ireturn (ge := simTge tprog) stack tf stackBlock nret
            rs' tm₁ (some resultReg) tm₂ hreturn hfree'')
      have hexec : Plus RTL.Step (simTge tprog)
          (.State stack tf (.Vptr stackBlock POfs.zero) ns rs tm) E0
          (.Returnstate stack (rs' # resultReg) tm₂) :=
        plus_right RTL.Step hexecExpr hstepTarget rfl
      exact ⟨.Returnstate stack (rs' # resultReg) tm₂, Or.inl hexec,
        .ret v (rs' # resultReg) (CminorSel.call_cont k) m' tm₂ stack
          hstacks hval hext₂⟩
  case step_label.regular f lbl body k sp e m tm stack tf ns rs map ncont
      exits gotos nret rret hwf hfun hstmt hcont henv hext =>
    cases hstmt
    case tr_Slabel target hlabel hat hbody =>
      refine ⟨.State stack tf sp ns rs tm, Or.inr ⟨.refl _, ?_⟩, ?_⟩
      · apply lt_state_intro
        simp [size_stmt]
      · exact .regular f body k sp e m tm stack tf ns rs map ncont exits
          gotos nret rret hwf hbody hfun hcont henv hext
  case step_goto.regular f lbl k sp e m body k' hfind tm stack tf ns rs map
      ncont exits gotos nret rret hwf hfun hstmt hcont henv hext =>
    cases hstmt
    case tr_Sgoto hlabel =>
      cases hfun
      case intro entry resultReg hresult hbody hstack =>
        obtain ⟨ns₂, nd₂, exits₂, hcode, hstmt', hcont'⟩ :=
          tr_find_label hlabel hfind hbody (tr_cont_call_cont hcont)
        refine ⟨.State stack tf sp ns₂ rs tm,
          Or.inl (plus_one RTL.Step ?_), ?_⟩
        · exact .exec_Inop stack tf sp ns rs tm ns₂ hcode
        · exact .regular f body k' sp e m tm stack tf ns₂ rs map nd₂
            exits₂ gotos nret rret hwf hstmt'
            (.intro entry resultReg hresult hbody hstack) hcont' henv hext
  case step_internal_function.call f vargs k m m' stackBlock e hargsTyped
      halloc hinit targs tm stack tf htrans hargs hstacks hext =>
    subst e
    simp only [RTLgen.transl_fundef, transf_partial_fundef] at htrans
    cases htf : RTLgen.transl_function f with
    | error msg => simp [htf] at htrans
    | ok tfn =>
        simp only [htf] at htrans
        cases htrans
        have htr := transl_function_charact htf
        cases htr with
        | tr_function_intro code rparams map₁ s₀ s₁ i₁ rvars map₂ s₂ i₂
            entry gotos nret resultReg result hparams hvars hresult hbody
            hreturn =>
          have hmatchEnv : match_env map₂
              (Cminor.set_locals f.fn_vars
                (Cminor.set_params vargs f.fn_params)) []
              (init_regs targs rparams) :=
            match_init_env_init_reg hparams hvars hargs
          obtain ⟨s₁Valid, hmap₁Valid⟩ :=
            add_vars_valid f.fn_params hparams (init_mapping_valid s₀)
          obtain ⟨s₂Valid, hmap₂Valid⟩ :=
            add_vars_valid f.fn_vars hvars hmap₁Valid
          have hwf : map_wf map₂ :=
            add_vars_wf hvars
              (add_vars_wf hparams init_mapping_wf (init_mapping_valid s₀))
              hmap₁Valid
          obtain ⟨tm', halloc', hext'⟩ :=
            Mem.alloc_extends hext halloc (lo₂ := 0)
              (hi₂ := f.fn_stackspace) (by omega) (by omega)
          have hargsTyped' : Val.has_argtype_list targs f.fn_sig.sig_args :=
            Val.has_argtype_list_lessdef vargs f.fn_sig.sig_args targs
              hargsTyped hargs
          let tf : RTL.Function :=
            { fn_sig := f.fn_sig
              fn_params := rparams
              fn_stacksize := f.fn_stackspace
              fn_code := code
              fn_entrypoint := entry }
          have hstepTarget : RTL.Step (simTge tprog)
              (.Callstate stack (.Internal tf) targs tm) E0
              (.State stack tf (.Vptr stackBlock POfs.zero) entry
                (init_regs targs rparams) tm') := by
            exact .exec_function_internal stack tf targs tm tm' stackBlock
              hargsTyped' halloc'
          have htrFun : tr_fun tf map₂ f gotos nret result :=
            .intro entry resultReg hresult hbody rfl
          have htrCont : tr_cont code map₂ k nret [] gotos nret result stack :=
            tr_cont_of_match_stacks hreturn hstacks
          refine ⟨.State stack tf (.Vptr stackBlock POfs.zero) entry
            (init_regs targs rparams) tm', Or.inl (plus_one RTL.Step ?_), ?_⟩
          · exact hstepTarget
          · exact .regular f f.fn_body k (.Vptr stackBlock POfs.zero)
              (Cminor.set_locals f.fn_vars
                (Cminor.set_params vargs f.fn_params)) m' tm' stack tf entry
              (init_regs targs rparams) map₂ nret [] gotos nret result hwf
              hbody htrFun htrCont hmatchEnv hext'
  case step_external_function.call t ef vargs k m vres m' hecall targs tm
      stack tf htrans hargs hstacks hext =>
    simp only [RTLgen.transl_fundef, transf_partial_fundef] at htrans
    cases htrans
    obtain ⟨tv, tm', hecall', hval, hext', hunchanged⟩ :=
      external_call_mem_extends ef (Genv.to_senv (simGe prog)) vargs m t
        vres m' tm targs hecall hext hargs
    have hecallTarget : external_call ef (Genv.to_senv (simTge tprog))
        targs tm t tv tm' :=
      external_call_symbols_preserved ef _ _ _ _ _ _ _
        (senv_preserved prog tprog TRANSL) hecall'
    refine ⟨.Returnstate stack tv tm', Or.inl (plus_one RTL.Step ?_), ?_⟩
    · exact .exec_function_external stack ef targs tv t tm tm' hecallTarget
    · exact .ret vres tv k m' tm' stack hstacks hval hext'
  case step_return.ret v dst f sp e k m tv tm stack hval hstacks hext =>
    cases hstacks with
    | call dst f sp e k r tf n rs stack map exits gotos nret rret hwf hfun
        henv hdst hcont =>
      refine ⟨.State stack tf sp n (rs # r <- tv) tm,
        Or.inl (plus_one RTL.Step ?_), ?_⟩
      · exact .exec_return r tf sp n rs stack tv tm
      · exact .regular f .Sskip k sp (Cminor.set_optvar dst v e) m tm
          stack tf n (rs # r <- tv) map n exits gotos nret rret hwf
          (.tr_Sskip n exits gotos nret rret) hfun hcont
          (match_env_update_dest hval hwf hdst henv) hext

omit [ExternalCalls] in
/-- `RTLgenproof.transl_initial_states`. -/
theorem transl_initial_states {s : CminorSel.State}
    (hinit : CminorSel.InitialState prog s) :
    ∃ r, RTL.InitialState tprog r ∧ match_states s r := by
  cases hinit with
  | initial_state_intro block f m₀ hmem hsymbol hfind hsig =>
      obtain ⟨tf, hfindTarget, htrans⟩ :=
        function_ptr_translated prog tprog TRANSL hfind
      refine ⟨.Callstate [] tf [] m₀, ?_, ?_⟩
      · apply RTL.InitialState.initial_state_intro block tf m₀
        · exact Genv.init_mem_transf_partial RTLgen.transl_fundef TRANSL hmem
        · rw [match_program_main TRANSL,
            symbols_preserved prog tprog TRANSL]
          exact hsymbol
        · exact hfindTarget
        · exact (sig_transl_function htrans).trans hsig
      · exact .call f [] [] .Kstop m₀ m₀ [] tf htrans .stop
          .lessdef_list_nil (Mem.extends_refl m₀)

omit [ExternalCalls] TRANSL in
/-- `RTLgenproof.transl_final_states`. -/
theorem transl_final_states {s : CminorSel.State} {rstate : RTL.State}
    {result : Int32} (hmatch : match_states s rstate)
    (hfinal : CminorSel.FinalState s result) : RTL.FinalState rstate result := by
  cases hfinal with
  | final_state_intro result m =>
      cases hmatch with
      | ret =>
          rename_i tv tm stack hval hstacks hext
          cases hstacks
          have heq : (.Vint result : Val) = tv :=
            lessdef_eq_of_ne_undef (by simp) hval
          subst tv
          exact .final_state_intro result tm

/-- `RTLgenproof.transf_program_correct`. -/
theorem transf_program_correct :
    Smallstep.ForwardSimulation (CminorSel.semantics prog)
      (RTL.semantics tprog) := by
  apply Smallstep.forward_simulation_star_wf
    (senv_preserved prog tprog TRANSL).2.1 match_states
    (fun _ hinit => transl_initial_states prog tprog TRANSL hinit)
    (fun _ _ _ hmatch hfinal => transl_final_states hmatch hfinal)
    lt_state lt_state_wf
  intro s₁ t s₂ hstep r₁ hmatch
  exact transl_step_correct prog tprog TRANSL hstep hmatch

end SemanticPreservation

end RTLgenproof
end LCC
