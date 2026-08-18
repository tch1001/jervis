/-
  LCC — Lean C Compiler
  Port of CompCert `cfrontend/SimplExprspec.v`.

  Relational specification of expression simplification.
-/
import LCC.Cfrontend.SimplExpr

namespace LCC
namespace SimplExprspec

open Ctypes Cop Clight SimplExpr

section Spec

variable (ce : composite_env)

/-! ## Relational specification of expression translation -/

/-- `SimplExprspec.final`. -/
def final (dst : destination) (a : Clight.expr) : List Clight.statement :=
  match dst with
  | .For_val | .For_effects => []
  | .For_set sd => do_set sd a

/-- `SimplExprspec.tr_is_bitfield_access`. -/
def tr_is_bitfield_access (l : Clight.expr) (bf : bitfield) : Prop :=
  match l with
  | .Efield r f _ =>
      ∃ co ofs,
        match Clight.typeof r with
        | .Tstruct id _ =>
            PTree.get id ce = some co ∧
              field_offset ce f co.co_members = .ok (ofs, bf)
        | .Tunion id _ =>
            PTree.get id ce = some co ∧
              union_field_offset ce f co.co_members = .ok (ofs, bf)
        | _ => False
  | _ => bf = .Full

mutual
  /-- `SimplExprspec.tr_expr`. -/
  inductive tr_expr : Clight.temp_env → destination → Csyntax.expr →
      List Clight.statement → Clight.expr → List Ident → Prop where
    | tr_var (le dst id ty tmp) :
        tr_expr le dst (.Evar id ty)
          (final dst (.Evar id ty)) (.Evar id ty) tmp
    | tr_deref (le dst e₁ ty sl₁ a₁ tmp)
        (h₁ : tr_expr le .For_val e₁ sl₁ a₁ tmp) :
        tr_expr le dst (.Ederef e₁ ty)
          (sl₁ ++ final dst (Ederef' a₁ ty)) (Ederef' a₁ ty) tmp
    | tr_field (le dst e₁ f ty sl₁ a₁ tmp)
        (h₁ : tr_expr le .For_val e₁ sl₁ a₁ tmp) :
        tr_expr le dst (.Efield e₁ f ty)
          (sl₁ ++ final dst (.Efield a₁ f ty)) (.Efield a₁ f ty) tmp
    | tr_val_effect (le v ty any tmp) :
        tr_expr le .For_effects (.Eval v ty) [] any tmp
    | tr_val_value (le v ty a tmp)
        (hty : Clight.typeof a = ty)
        (heval : ∀ tge e le' m,
          (∀ id, id ∈ tmp → PTree.get id le' = PTree.get id le) →
          Clight.eval_expr tge e le' m a v) :
        tr_expr le .For_val (.Eval v ty) [] a tmp
    | tr_val_set (le sd v ty a any tmp)
        (hty : Clight.typeof a = ty)
        (heval : ∀ tge e le' m,
          (∀ id, id ∈ tmp → PTree.get id le' = PTree.get id le) →
          Clight.eval_expr tge e le' m a v) :
        tr_expr le (.For_set sd) (.Eval v ty) (do_set sd a) any tmp
    | tr_sizeof (le dst ty' ty tmp) :
        tr_expr le dst (.Esizeof ty' ty)
          (final dst (.Esizeof ty' ty)) (.Esizeof ty' ty) tmp
    | tr_alignof (le dst ty' ty tmp) :
        tr_expr le dst (.Ealignof ty' ty)
          (final dst (.Ealignof ty' ty)) (.Ealignof ty' ty) tmp
    | tr_valof (le dst e₁ ty tmp sl₁ a₁ tmp₁ sl₂ a₂ tmp₂)
        (h₁ : tr_expr le .For_val e₁ sl₁ a₁ tmp₁)
        (h₂ : tr_rvalof (Csyntax.typeof e₁) a₁ sl₂ a₂ tmp₂)
        (hdisj : ListDisjoint tmp₁ tmp₂)
        (hsub₁ : tmp₁ ⊆ tmp) (hsub₂ : tmp₂ ⊆ tmp) :
        tr_expr le dst (.Evalof e₁ ty)
          (sl₁ ++ sl₂ ++ final dst a₂) a₂ tmp
    | tr_addrof (le dst e₁ ty tmp sl₁ a₁)
        (h₁ : tr_expr le .For_val e₁ sl₁ a₁ tmp) :
        tr_expr le dst (.Eaddrof e₁ ty)
          (sl₁ ++ final dst (Eaddrof' a₁ ty)) (Eaddrof' a₁ ty) tmp
    | tr_unop (le dst op e₁ ty tmp sl₁ a₁)
        (h₁ : tr_expr le .For_val e₁ sl₁ a₁ tmp) :
        tr_expr le dst (.Eunop op e₁ ty)
          (sl₁ ++ final dst (.Eunop op a₁ ty)) (.Eunop op a₁ ty) tmp
    | tr_binop (le dst op e₁ e₂ ty sl₁ a₁ tmp₁ sl₂ a₂ tmp₂ tmp)
        (h₁ : tr_expr le .For_val e₁ sl₁ a₁ tmp₁)
        (h₂ : tr_expr le .For_val e₂ sl₂ a₂ tmp₂)
        (hdisj : ListDisjoint tmp₁ tmp₂)
        (hsub₁ : tmp₁ ⊆ tmp) (hsub₂ : tmp₂ ⊆ tmp) :
        tr_expr le dst (.Ebinop op e₁ e₂ ty)
          (sl₁ ++ sl₂ ++ final dst (.Ebinop op a₁ a₂ ty))
          (.Ebinop op a₁ a₂ ty) tmp
    | tr_cast_effects (le e₁ ty sl₁ a₁ any tmp)
        (h₁ : tr_expr le .For_effects e₁ sl₁ a₁ tmp) :
        tr_expr le .For_effects (.Ecast e₁ ty) sl₁ any tmp
    | tr_cast_val (le dst e₁ ty sl₁ a₁ tmp)
        (h₁ : tr_expr le .For_val e₁ sl₁ a₁ tmp) :
        tr_expr le dst (.Ecast e₁ ty)
          (sl₁ ++ final dst (.Ecast a₁ ty)) (.Ecast a₁ ty) tmp
    | tr_seqand_val (le e₁ e₂ ty sl₁ a₁ tmp₁ t sl₂ a₂ tmp₂ tmp)
        (h₁ : tr_expr le .For_val e₁ sl₁ a₁ tmp₁)
        (h₂ : tr_expr le (.For_set (.SDbase type_bool ty t)) e₂ sl₂ a₂ tmp₂)
        (hdisj : ListDisjoint tmp₁ tmp₂)
        (hsub₁ : tmp₁ ⊆ tmp) (hsub₂ : tmp₂ ⊆ tmp)
        (ht : t ∈ tmp) :
        tr_expr le .For_val (.Eseqand e₁ e₂ ty)
          (sl₁ ++ [makeif a₁ (makeseq sl₂)
            (.Sset t (.Econst_int I32.zero ty))]) (.Etempvar t ty) tmp
    | tr_seqand_effects (le e₁ e₂ ty sl₁ a₁ tmp₁ sl₂ a₂ tmp₂ any tmp)
        (h₁ : tr_expr le .For_val e₁ sl₁ a₁ tmp₁)
        (h₂ : tr_expr le .For_effects e₂ sl₂ a₂ tmp₂)
        (hdisj : ListDisjoint tmp₁ tmp₂)
        (hsub₁ : tmp₁ ⊆ tmp) (hsub₂ : tmp₂ ⊆ tmp) :
        tr_expr le .For_effects (.Eseqand e₁ e₂ ty)
          (sl₁ ++ [makeif a₁ (makeseq sl₂) .Sskip]) any tmp
    | tr_seqand_set (le sd e₁ e₂ ty sl₁ a₁ tmp₁ t sl₂ a₂ tmp₂ any tmp)
        (h₁ : tr_expr le .For_val e₁ sl₁ a₁ tmp₁)
        (h₂ : tr_expr le (.For_set (.SDcons type_bool ty t sd)) e₂ sl₂ a₂ tmp₂)
        (hdisj : ListDisjoint tmp₁ tmp₂)
        (hsub₁ : tmp₁ ⊆ tmp) (hsub₂ : tmp₂ ⊆ tmp)
        (ht : t ∈ tmp) :
        tr_expr le (.For_set sd) (.Eseqand e₁ e₂ ty)
          (sl₁ ++ [makeif a₁ (makeseq sl₂)
            (makeseq (do_set sd (.Econst_int I32.zero ty)))]) any tmp
    | tr_seqor_val (le e₁ e₂ ty sl₁ a₁ tmp₁ t sl₂ a₂ tmp₂ tmp)
        (h₁ : tr_expr le .For_val e₁ sl₁ a₁ tmp₁)
        (h₂ : tr_expr le (.For_set (.SDbase type_bool ty t)) e₂ sl₂ a₂ tmp₂)
        (hdisj : ListDisjoint tmp₁ tmp₂)
        (hsub₁ : tmp₁ ⊆ tmp) (hsub₂ : tmp₂ ⊆ tmp)
        (ht : t ∈ tmp) :
        tr_expr le .For_val (.Eseqor e₁ e₂ ty)
          (sl₁ ++ [makeif a₁ (.Sset t (.Econst_int I32.one ty))
            (makeseq sl₂)]) (.Etempvar t ty) tmp
    | tr_seqor_effects (le e₁ e₂ ty sl₁ a₁ tmp₁ sl₂ a₂ tmp₂ any tmp)
        (h₁ : tr_expr le .For_val e₁ sl₁ a₁ tmp₁)
        (h₂ : tr_expr le .For_effects e₂ sl₂ a₂ tmp₂)
        (hdisj : ListDisjoint tmp₁ tmp₂)
        (hsub₁ : tmp₁ ⊆ tmp) (hsub₂ : tmp₂ ⊆ tmp) :
        tr_expr le .For_effects (.Eseqor e₁ e₂ ty)
          (sl₁ ++ [makeif a₁ .Sskip (makeseq sl₂)]) any tmp
    | tr_seqor_set (le sd e₁ e₂ ty sl₁ a₁ tmp₁ t sl₂ a₂ tmp₂ any tmp)
        (h₁ : tr_expr le .For_val e₁ sl₁ a₁ tmp₁)
        (h₂ : tr_expr le (.For_set (.SDcons type_bool ty t sd)) e₂ sl₂ a₂ tmp₂)
        (hdisj : ListDisjoint tmp₁ tmp₂)
        (hsub₁ : tmp₁ ⊆ tmp) (hsub₂ : tmp₂ ⊆ tmp)
        (ht : t ∈ tmp) :
        tr_expr le (.For_set sd) (.Eseqor e₁ e₂ ty)
          (sl₁ ++ [makeif a₁ (makeseq (do_set sd (.Econst_int I32.one ty)))
            (makeseq sl₂)]) any tmp
    | tr_condition_val (le e₁ e₂ e₃ ty sl₁ a₁ tmp₁ sl₂ a₂ tmp₂
        sl₃ a₃ tmp₃ t tmp)
        (h₁ : tr_expr le .For_val e₁ sl₁ a₁ tmp₁)
        (h₂ : tr_expr le (.For_set (.SDbase ty ty t)) e₂ sl₂ a₂ tmp₂)
        (h₃ : tr_expr le (.For_set (.SDbase ty ty t)) e₃ sl₃ a₃ tmp₃)
        (hdisj₁₂ : ListDisjoint tmp₁ tmp₂)
        (hdisj₁₃ : ListDisjoint tmp₁ tmp₃)
        (hsub₁ : tmp₁ ⊆ tmp) (hsub₂ : tmp₂ ⊆ tmp)
        (hsub₃ : tmp₃ ⊆ tmp) (ht : t ∈ tmp) :
        tr_expr le .For_val (.Econdition e₁ e₂ e₃ ty)
          (sl₁ ++ [makeif a₁ (makeseq sl₂) (makeseq sl₃)])
          (.Etempvar t ty) tmp
    | tr_condition_effects (le e₁ e₂ e₃ ty sl₁ a₁ tmp₁ sl₂ a₂ tmp₂
        sl₃ a₃ tmp₃ any tmp)
        (h₁ : tr_expr le .For_val e₁ sl₁ a₁ tmp₁)
        (h₂ : tr_expr le .For_effects e₂ sl₂ a₂ tmp₂)
        (h₃ : tr_expr le .For_effects e₃ sl₃ a₃ tmp₃)
        (hdisj₁₂ : ListDisjoint tmp₁ tmp₂)
        (hdisj₁₃ : ListDisjoint tmp₁ tmp₃)
        (hsub₁ : tmp₁ ⊆ tmp) (hsub₂ : tmp₂ ⊆ tmp)
        (hsub₃ : tmp₃ ⊆ tmp) :
        tr_expr le .For_effects (.Econdition e₁ e₂ e₃ ty)
          (sl₁ ++ [makeif a₁ (makeseq sl₂) (makeseq sl₃)]) any tmp
    | tr_condition_set (le sd t e₁ e₂ e₃ ty sl₁ a₁ tmp₁ sl₂ a₂ tmp₂
        sl₃ a₃ tmp₃ any tmp)
        (h₁ : tr_expr le .For_val e₁ sl₁ a₁ tmp₁)
        (h₂ : tr_expr le (.For_set (.SDcons ty ty t sd)) e₂ sl₂ a₂ tmp₂)
        (h₃ : tr_expr le (.For_set (.SDcons ty ty t sd)) e₃ sl₃ a₃ tmp₃)
        (hdisj₁₂ : ListDisjoint tmp₁ tmp₂)
        (hdisj₁₃ : ListDisjoint tmp₁ tmp₃)
        (hsub₁ : tmp₁ ⊆ tmp) (hsub₂ : tmp₂ ⊆ tmp)
        (hsub₃ : tmp₃ ⊆ tmp) (ht : t ∈ tmp) :
        tr_expr le (.For_set sd) (.Econdition e₁ e₂ e₃ ty)
          (sl₁ ++ [makeif a₁ (makeseq sl₂) (makeseq sl₃)]) any tmp
    | tr_assign_effects (le e₁ e₂ ty sl₁ a₁ tmp₁ sl₂ a₂ tmp₂ bf any tmp)
        (h₁ : tr_expr le .For_val e₁ sl₁ a₁ tmp₁)
        (h₂ : tr_expr le .For_val e₂ sl₂ a₂ tmp₂)
        (hdisj : ListDisjoint tmp₁ tmp₂)
        (hsub₁ : tmp₁ ⊆ tmp) (hsub₂ : tmp₂ ⊆ tmp)
        (hbf : tr_is_bitfield_access ce a₁ bf) :
        tr_expr le .For_effects (.Eassign e₁ e₂ ty)
          (sl₁ ++ sl₂ ++ [make_assign bf a₁ a₂]) any tmp
    | tr_assign_val (le dst e₁ e₂ ty sl₁ a₁ tmp₁ sl₂ a₂ tmp₂ t tmp ty₁ ty₂ bf)
        (h₁ : tr_expr le .For_val e₁ sl₁ a₁ tmp₁)
        (h₂ : tr_expr le .For_val e₂ sl₂ a₂ tmp₂)
        (hsub₁ : tmp₁ ⊆ tmp) (hsub₂ : tmp₂ ⊆ tmp)
        (hdisj : ListDisjoint tmp₁ tmp₂)
        (ht : t ∈ tmp) (ht₁ : t ∉ tmp₁) (ht₂ : t ∉ tmp₂)
        (hty₁ : ty₁ = Csyntax.typeof e₁) (hty₂ : ty₂ = Csyntax.typeof e₂)
        (hbf : tr_is_bitfield_access ce a₁ bf) :
        tr_expr le dst (.Eassign e₁ e₂ ty)
          (sl₁ ++ sl₂ ++
            [.Sset t (.Ecast a₂ ty₁),
             make_assign bf a₁ (.Etempvar t ty₁)] ++
            final dst (make_assign_value bf (.Etempvar t ty₁)))
          (make_assign_value bf (.Etempvar t ty₁)) tmp
    | tr_assignop_effects (le op e₁ e₂ tyres ty ty₁ sl₁ a₁ tmp₁ sl₂ a₂ tmp₂
        bf sl₃ a₃ tmp₃ any tmp)
        (h₁ : tr_expr le .For_val e₁ sl₁ a₁ tmp₁)
        (h₂ : tr_expr le .For_val e₂ sl₂ a₂ tmp₂)
        (hty₁ : ty₁ = Csyntax.typeof e₁)
        (h₃ : tr_rvalof ty₁ a₁ sl₃ a₃ tmp₃)
        (hd₁₂ : ListDisjoint tmp₁ tmp₂) (hd₁₃ : ListDisjoint tmp₁ tmp₃)
        (hd₂₃ : ListDisjoint tmp₂ tmp₃)
        (hs₁ : tmp₁ ⊆ tmp) (hs₂ : tmp₂ ⊆ tmp) (hs₃ : tmp₃ ⊆ tmp)
        (hbf : tr_is_bitfield_access ce a₁ bf) :
        tr_expr le .For_effects (.Eassignop op e₁ e₂ tyres ty)
          (sl₁ ++ sl₂ ++ sl₃ ++ [make_assign bf a₁ (.Ebinop op a₃ a₂ tyres)]) any tmp
    | tr_assignop_val (le dst op e₁ e₂ tyres ty sl₁ a₁ tmp₁ sl₂ a₂ tmp₂
        sl₃ a₃ tmp₃ t bf tmp ty₁)
        (h₁ : tr_expr le .For_val e₁ sl₁ a₁ tmp₁)
        (h₂ : tr_expr le .For_val e₂ sl₂ a₂ tmp₂)
        (h₃ : tr_rvalof ty₁ a₁ sl₃ a₃ tmp₃)
        (hd₁₂ : ListDisjoint tmp₁ tmp₂) (hd₁₃ : ListDisjoint tmp₁ tmp₃)
        (hd₂₃ : ListDisjoint tmp₂ tmp₃)
        (hs₁ : tmp₁ ⊆ tmp) (hs₂ : tmp₂ ⊆ tmp) (hs₃ : tmp₃ ⊆ tmp)
        (ht : t ∈ tmp) (ht₁ : t ∉ tmp₁) (ht₂ : t ∉ tmp₂) (ht₃ : t ∉ tmp₃)
        (hty₁ : ty₁ = Csyntax.typeof e₁)
        (hbf : tr_is_bitfield_access ce a₁ bf) :
        tr_expr le dst (.Eassignop op e₁ e₂ tyres ty)
          (sl₁ ++ sl₂ ++ sl₃ ++
            [.Sset t (.Ecast (.Ebinop op a₃ a₂ tyres) ty₁),
             make_assign bf a₁ (.Etempvar t ty₁)] ++
            final dst (make_assign_value bf (.Etempvar t ty₁)))
          (make_assign_value bf (.Etempvar t ty₁)) tmp
    | tr_postincr_effects (le id e₁ ty ty₁ sl₁ a₁ tmp₁ sl₂ a₂ tmp₂ bf any tmp)
        (h₁ : tr_expr le .For_val e₁ sl₁ a₁ tmp₁)
        (h₂ : tr_rvalof ty₁ a₁ sl₂ a₂ tmp₂)
        (hty₁ : ty₁ = Csyntax.typeof e₁)
        (hs₁ : tmp₁ ⊆ tmp) (hs₂ : tmp₂ ⊆ tmp)
        (hdisj : ListDisjoint tmp₁ tmp₂)
        (hbf : tr_is_bitfield_access ce a₁ bf) :
        tr_expr le .For_effects (.Epostincr id e₁ ty)
          (sl₁ ++ sl₂ ++ [make_assign bf a₁ (transl_incrdecr id a₂ ty₁)]) any tmp
    | tr_postincr_val (le dst id e₁ ty sl₁ a₁ tmp₁ bf t ty₁ tmp)
        (h₁ : tr_expr le .For_val e₁ sl₁ a₁ tmp₁)
        (hsub : tmp₁ ⊆ tmp) (ht : t ∈ tmp) (hnot : t ∉ tmp₁)
        (hty₁ : ty₁ = Csyntax.typeof e₁)
        (hbf : tr_is_bitfield_access ce a₁ bf) :
        tr_expr le dst (.Epostincr id e₁ ty)
          (sl₁ ++ [make_set bf t a₁,
            make_assign bf a₁ (transl_incrdecr id (.Etempvar t ty₁) ty₁)] ++
            final dst (.Etempvar t ty₁)) (.Etempvar t ty₁) tmp
    | tr_comma (le dst e₁ e₂ ty sl₁ a₁ tmp₁ sl₂ a₂ tmp₂ tmp)
        (h₁ : tr_expr le .For_effects e₁ sl₁ a₁ tmp₁)
        (h₂ : tr_expr le dst e₂ sl₂ a₂ tmp₂)
        (hdisj : ListDisjoint tmp₁ tmp₂)
        (hs₁ : tmp₁ ⊆ tmp) (hs₂ : tmp₂ ⊆ tmp) :
        tr_expr le dst (.Ecomma e₁ e₂ ty) (sl₁ ++ sl₂) a₂ tmp
    | tr_call_effects (le e₁ el₂ ty sl₁ a₁ tmp₁ sl₂ al₂ tmp₂ any tmp)
        (h₁ : tr_expr le .For_val e₁ sl₁ a₁ tmp₁)
        (h₂ : tr_exprlist le el₂ sl₂ al₂ tmp₂)
        (hdisj : ListDisjoint tmp₁ tmp₂)
        (hs₁ : tmp₁ ⊆ tmp) (hs₂ : tmp₂ ⊆ tmp) :
        tr_expr le .For_effects (.Ecall e₁ el₂ ty)
          (sl₁ ++ sl₂ ++ [.Scall none a₁ al₂]) any tmp
    | tr_call_val (le dst e₁ el₂ ty sl₁ a₁ tmp₁ sl₂ al₂ tmp₂ t tmp)
        (hdst : dst ≠ .For_effects)
        (h₁ : tr_expr le .For_val e₁ sl₁ a₁ tmp₁)
        (h₂ : tr_exprlist le el₂ sl₂ al₂ tmp₂)
        (hdisj : ListDisjoint tmp₁ tmp₂) (ht : t ∈ tmp)
        (hs₁ : tmp₁ ⊆ tmp) (hs₂ : tmp₂ ⊆ tmp) :
        tr_expr le dst (.Ecall e₁ el₂ ty)
          (sl₁ ++ sl₂ ++ [.Scall (some t) a₁ al₂] ++ final dst (.Etempvar t ty))
          (.Etempvar t ty) tmp
    | tr_builtin_effects (le ef tyargs el ty sl al tmp₁ any tmp)
        (h₁ : tr_exprlist le el sl al tmp₁) (hsub : tmp₁ ⊆ tmp) :
        tr_expr le .For_effects (.Ebuiltin ef tyargs el ty)
          (sl ++ [.Sbuiltin none ef tyargs al]) any tmp
    | tr_builtin_val (le dst ef tyargs el ty sl al tmp₁ t tmp)
        (hdst : dst ≠ .For_effects)
        (h₁ : tr_exprlist le el sl al tmp₁)
        (ht : t ∈ tmp) (hsub : tmp₁ ⊆ tmp) :
        tr_expr le dst (.Ebuiltin ef tyargs el ty)
          (sl ++ [.Sbuiltin (some t) ef tyargs al] ++ final dst (.Etempvar t ty))
          (.Etempvar t ty) tmp
    | tr_paren_val (le e₁ tycast ty sl₁ a₁ t tmp)
        (h₁ : tr_expr le (.For_set (.SDbase tycast ty t)) e₁ sl₁ a₁ tmp)
        (ht : t ∈ tmp) :
        tr_expr le .For_val (.Eparen e₁ tycast ty) sl₁ (.Etempvar t ty) tmp
    | tr_paren_effects (le e₁ tycast ty sl₁ a₁ tmp any)
        (h₁ : tr_expr le .For_effects e₁ sl₁ a₁ tmp) :
        tr_expr le .For_effects (.Eparen e₁ tycast ty) sl₁ any tmp
    | tr_paren_set (le t sd e₁ tycast ty sl₁ a₁ tmp any)
        (h₁ : tr_expr le (.For_set (.SDcons tycast ty t sd)) e₁ sl₁ a₁ tmp)
        (ht : t ∈ tmp) :
        tr_expr le (.For_set sd) (.Eparen e₁ tycast ty) sl₁ any tmp

  /-- `SimplExprspec.tr_exprlist`. -/
  inductive tr_exprlist : Clight.temp_env → Csyntax.exprlist →
      List Clight.statement → List Clight.expr → List Ident → Prop where
    | tr_nil (le tmp) : tr_exprlist le .Enil [] [] tmp
    | tr_cons (le e₁ el₂ sl₁ a₁ tmp₁ sl₂ al₂ tmp₂ tmp)
        (h₁ : tr_expr le .For_val e₁ sl₁ a₁ tmp₁)
        (h₂ : tr_exprlist le el₂ sl₂ al₂ tmp₂)
        (hdisj : ListDisjoint tmp₁ tmp₂)
        (hs₁ : tmp₁ ⊆ tmp) (hs₂ : tmp₂ ⊆ tmp) :
        tr_exprlist le (.Econs e₁ el₂) (sl₁ ++ sl₂) (a₁ :: al₂) tmp

  /-- `SimplExprspec.tr_rvalof`. -/
  inductive tr_rvalof : Ctypes.type → Clight.expr → List Clight.statement →
      Clight.expr → List Ident → Prop where
    | tr_rvalof_nonvol (ty a tmp)
        (hvol : type_is_volatile ty = false) :
        tr_rvalof ty a [] a tmp
    | tr_rvalof_vol (ty a t bf tmp)
        (hvol : type_is_volatile ty = true) (ht : t ∈ tmp)
        (hbf : tr_is_bitfield_access ce a bf) :
        tr_rvalof ty a [make_set bf t a] (.Etempvar t ty) tmp
end

/-! ## Top-level expressions and statements -/

/-- `SimplExprspec.tr_top`. -/
inductive tr_top (ge : Clight.genv) (e : Clight.env) (le : Clight.temp_env)
    (m : Mem) : destination → Csyntax.expr → List Clight.statement →
      Clight.expr → List Ident → Prop where
  | tr_top_val_val (v ty a tmp)
      (hty : Clight.typeof a = ty) (heval : Clight.eval_expr ge e le m a v) :
      tr_top ge e le m .For_val (.Eval v ty) [] a tmp
  | tr_top_base (dst r sl a tmp)
      (htr : tr_expr ce le dst r sl a tmp) :
      tr_top ge e le m dst r sl a tmp

/-- `SimplExprspec.tr_expression`. -/
inductive tr_expression : Csyntax.expr → Clight.statement → Clight.expr → Prop where
  | tr_expression_intro (r sl a tmps)
      (htr : ∀ ge e le m, tr_top ce ge e le m .For_val r sl a tmps) :
      tr_expression r (makeseq sl) a

/-- `SimplExprspec.tr_expr_stmt`. -/
inductive tr_expr_stmt : Csyntax.expr → Clight.statement → Prop where
  | tr_expr_stmt_intro (r sl a tmps)
      (htr : ∀ ge e le m, tr_top ce ge e le m .For_effects r sl a tmps) :
      tr_expr_stmt r (makeseq sl)

/-- `SimplExprspec.tr_if`. -/
inductive tr_if : Csyntax.expr → Clight.statement → Clight.statement →
    Clight.statement → Prop where
  | tr_if_intro (r s₁ s₂ sl a tmps)
      (htr : ∀ ge e le m, tr_top ce ge e le m .For_val r sl a tmps) :
      tr_if r s₁ s₂ (makeseq (sl ++ [makeif a s₁ s₂]))

mutual
  /-- `SimplExprspec.tr_stmt`. -/
  inductive tr_stmt : Csyntax.statement → Clight.statement → Prop where
    | tr_skip : tr_stmt .Sskip .Sskip
    | tr_do (r s) (h : tr_expr_stmt ce r s) : tr_stmt (.Sdo r) s
    | tr_seq (s₁ s₂ ts₁ ts₂) (h₁ : tr_stmt s₁ ts₁) (h₂ : tr_stmt s₂ ts₂) :
        tr_stmt (.Ssequence s₁ s₂) (.Ssequence ts₁ ts₂)
    | tr_ifthenelse_empty (r s' a) (h : tr_expression ce r s' a) :
        tr_stmt (.Sifthenelse r .Sskip .Sskip) (.Ssequence s' .Sskip)
    | tr_ifthenelse (r s₁ s₂ s' a ts₁ ts₂)
        (hr : tr_expression ce r s' a) (h₁ : tr_stmt s₁ ts₁) (h₂ : tr_stmt s₂ ts₂) :
        tr_stmt (.Sifthenelse r s₁ s₂) (.Ssequence s' (.Sifthenelse a ts₁ ts₂))
    | tr_while (r s₁ s' ts₁) (hr : tr_if ce r .Sskip .Sbreak s') (h₁ : tr_stmt s₁ ts₁) :
        tr_stmt (.Swhile r s₁) (.Sloop (.Ssequence s' ts₁) .Sskip)
    | tr_dowhile (r s₁ s' ts₁) (hr : tr_if ce r .Sskip .Sbreak s') (h₁ : tr_stmt s₁ ts₁) :
        tr_stmt (.Sdowhile r s₁) (.Sloop ts₁ s')
    | tr_for_1 (r s₃ s₄ s' ts₃ ts₄) (hr : tr_if ce r .Sskip .Sbreak s')
        (h₃ : tr_stmt s₃ ts₃) (h₄ : tr_stmt s₄ ts₄) :
        tr_stmt (.Sfor .Sskip r s₃ s₄) (.Sloop (.Ssequence s' ts₄) ts₃)
    | tr_for_2 (s₁ r s₃ s₄ s' ts₁ ts₃ ts₄) (hn : s₁ ≠ .Sskip)
        (hr : tr_if ce r .Sskip .Sbreak s') (h₁ : tr_stmt s₁ ts₁)
        (h₃ : tr_stmt s₃ ts₃) (h₄ : tr_stmt s₄ ts₄) :
        tr_stmt (.Sfor s₁ r s₃ s₄)
          (.Ssequence ts₁ (.Sloop (.Ssequence s' ts₄) ts₃))
    | tr_break : tr_stmt .Sbreak .Sbreak
    | tr_continue : tr_stmt .Scontinue .Scontinue
    | tr_return_none : tr_stmt (.Sreturn none) (.Sreturn none)
    | tr_return_some (r s' a) (h : tr_expression ce r s' a) :
        tr_stmt (.Sreturn (some r)) (.Ssequence s' (.Sreturn (some a)))
    | tr_switch (r ls s' a tls) (hr : tr_expression ce r s' a)
        (hls : tr_lblstmts ls tls) :
        tr_stmt (.Sswitch r ls) (.Ssequence s' (.Sswitch a tls))
    | tr_label (lbl s ts) (h : tr_stmt s ts) : tr_stmt (.Slabel lbl s) (.Slabel lbl ts)
    | tr_goto (lbl) : tr_stmt (.Sgoto lbl) (.Sgoto lbl)

  /-- `SimplExprspec.tr_lblstmts`. -/
  inductive tr_lblstmts : Csyntax.labeled_statements → Clight.labeled_statements → Prop where
    | tr_ls_nil : tr_lblstmts .LSnil .LSnil
    | tr_ls_cons (c s ls ts tls) (hs : tr_stmt s ts) (hls : tr_lblstmts ls tls) :
        tr_lblstmts (.LScons c s ls) (.LScons c ts tls)
end

/-! ## Invariance and monotonicity -/

private theorem temp_env_agree_subset {xs ys : List Ident}
    {le₁ le₂ : Clight.temp_env} (hsub : xs ⊆ ys)
    (hagrees : ∀ x, x ∈ ys → PTree.get x le₁ = PTree.get x le₂) :
    ∀ x, x ∈ xs → PTree.get x le₁ = PTree.get x le₂ := by
  intro x hx
  exact hagrees x (hsub hx)

private theorem temp_env_agree_trans {xs : List Ident}
    {le₁ le₂ le₃ : Clight.temp_env}
    (h₁₂ : ∀ x, x ∈ xs → PTree.get x le₁ = PTree.get x le₂)
    (h₂₃ : ∀ x, x ∈ xs → PTree.get x le₂ = PTree.get x le₃) :
    ∀ x, x ∈ xs → PTree.get x le₁ = PTree.get x le₃ := by
  intro x hx
  exact (h₁₂ x hx).trans (h₂₃ x hx)

/-- `SimplExprspec.tr_expr_invariant`. -/
theorem tr_expr_invariant {le dst r sl a tmps}
    (htr : tr_expr ce le dst r sl a tmps) :
    ∀ le', (∀ x, x ∈ tmps → PTree.get x le' = PTree.get x le) →
      tr_expr ce le' dst r sl a tmps := by
  induction htr using (tr_expr.rec
    (motive_2 := fun le rl sl al tmps _ =>
      ∀ le', (∀ x, x ∈ tmps → PTree.get x le' = PTree.get x le) →
        tr_exprlist ce le' rl sl al tmps)
    (motive_3 := fun ty a sl b tmps _ =>
      ∀ (_ : Unit), True → tr_rvalof ce ty a sl b tmps))
  all_goals (try intro le' heq)
  all_goals constructor
  all_goals (try intros)
  all_goals solve_by_elim [temp_env_agree_subset, temp_env_agree_trans]

/-- `SimplExprspec.tr_exprlist_invariant`. -/
theorem tr_exprlist_invariant {le rl sl al tmps}
    (htr : tr_exprlist ce le rl sl al tmps) :
    ∀ le', (∀ x, x ∈ tmps → PTree.get x le' = PTree.get x le) →
      tr_exprlist ce le' rl sl al tmps := by
  induction htr using (tr_exprlist.rec
    (motive_1 := fun le dst r sl a tmps _ =>
      ∀ le', (∀ x, x ∈ tmps → PTree.get x le' = PTree.get x le) →
        tr_expr ce le' dst r sl a tmps)
    (motive_3 := fun ty a sl b tmps _ =>
      ∀ (_ : Unit), True → tr_rvalof ce ty a sl b tmps))
  all_goals (try intro le' heq)
  all_goals constructor
  all_goals (try intros)
  all_goals solve_by_elim [temp_env_agree_subset, temp_env_agree_trans]

/-- `SimplExprspec.tr_rvalof_monotone`. -/
theorem tr_rvalof_monotone {ty a sl b tmps}
    (htr : tr_rvalof ce ty a sl b tmps) {tmps' : List Ident}
    (hsub : tmps ⊆ tmps') : tr_rvalof ce ty a sl b tmps' := by
  cases htr with
  | tr_rvalof_nonvol _ _ _ hvol => exact .tr_rvalof_nonvol _ _ _ hvol
  | tr_rvalof_vol _ _ _ _ _ hvol ht hbf =>
      exact .tr_rvalof_vol _ _ _ _ _ hvol (hsub ht) hbf

/-- `SimplExprspec.tr_expr_monotone`. -/
theorem tr_expr_monotone {le dst r sl a tmps}
    (htr : tr_expr ce le dst r sl a tmps) :
    ∀ {tmps'}, tmps ⊆ tmps' → tr_expr ce le dst r sl a tmps' := by
  induction htr using (tr_expr.rec
    (motive_2 := fun le rl sl al tmps _ =>
      ∀ {tmps'}, tmps ⊆ tmps' → tr_exprlist ce le rl sl al tmps')
    (motive_3 := fun ty a sl b tmps _ =>
      ∀ {tmps'}, tmps ⊆ tmps' → tr_rvalof ce ty a sl b tmps'))
  all_goals (try intro tmps' hsub)
  all_goals constructor
  all_goals (try intros)
  all_goals solve_by_elim [temp_env_agree_subset, List.Subset.trans]

/-- `SimplExprspec.tr_exprlist_monotone`. -/
theorem tr_exprlist_monotone {le rl sl al tmps}
    (htr : tr_exprlist ce le rl sl al tmps) :
    ∀ {tmps'}, tmps ⊆ tmps' → tr_exprlist ce le rl sl al tmps' := by
  induction htr using (tr_exprlist.rec
    (motive_1 := fun le dst r sl a tmps _ =>
      ∀ {tmps'}, tmps ⊆ tmps' → tr_expr ce le dst r sl a tmps')
    (motive_3 := fun ty a sl b tmps _ =>
      ∀ {tmps'}, tmps ⊆ tmps' → tr_rvalof ce ty a sl b tmps'))
  all_goals (try intro tmps' hsub)
  all_goals constructor
  all_goals (try intros)
  all_goals solve_by_elim [temp_env_agree_subset, List.Subset.trans]

/-! ## Properties of the generator monad -/

/-- `SimplExprspec.bind_inversion`. -/
theorem bind_inversion {A B : Type} {f : mon A} {g : A → mon B}
    {y : B} {z₁ z₃ : generator}
    {I : Pos.le z₁.gen_next z₃.gen_next}
    (h : SimplExpr.bind f g z₁ = result.Res y z₃ I) :
    ∃ (x : A) (z₂ : generator) (I₁ : Pos.le z₁.gen_next z₂.gen_next)
      (I₂ : Pos.le z₂.gen_next z₃.gen_next),
      f z₁ = .Res x z₂ I₁ ∧ g x z₂ = .Res y z₃ I₂ := by
  unfold SimplExpr.bind at h
  split at h <;> rename_i hfx
  · contradiction
  · split at h <;> rename_i hfg
    · contradiction
    · cases h
      exact ⟨_, _, _, _, hfx, hfg⟩

/-- `SimplExprspec.bind2_inversion`. -/
theorem bind2_inversion {A B C : Type} {f : mon (A × B)}
    {g : A → B → mon C} {y : C} {z₁ z₃ : generator}
    {I : Pos.le z₁.gen_next z₃.gen_next}
    (h : bind2 f g z₁ = .Res y z₃ I) :
    ∃ (x₁ : A) (x₂ : B) (z₂ : generator)
      (I₁ : Pos.le z₁.gen_next z₂.gen_next)
      (I₂ : Pos.le z₂.gen_next z₃.gen_next),
      f z₁ = .Res (x₁, x₂) z₂ I₁ ∧
        g x₁ x₂ z₂ = .Res y z₃ I₂ := by
  unfold bind2 at h
  obtain ⟨x, z₂, I₁, I₂, hfx, hfg⟩ := bind_inversion h
  rcases x with ⟨x₁, x₂⟩
  exact ⟨x₁, x₂, z₂, I₁, I₂, hfx, hfg⟩

private theorem bind_pair_inversion {A B C : Type} {f : mon (A × B)}
    {g : A × B → mon C} {y : C} {z₁ z₃ : generator}
    {I : Pos.le z₁.gen_next z₃.gen_next}
    (h : SimplExpr.bind f g z₁ = .Res y z₃ I) :
    ∃ (x₁ : A) (x₂ : B) (z₂ : generator)
      (I₁ : Pos.le z₁.gen_next z₂.gen_next)
      (I₂ : Pos.le z₂.gen_next z₃.gen_next),
      f z₁ = .Res (x₁, x₂) z₂ I₁ ∧
        g (x₁, x₂) z₂ = .Res y z₃ I₂ := by
  obtain ⟨x, z₂, I₁, I₂, hfx, hfg⟩ := bind_inversion h
  rcases x with ⟨x₁, x₂⟩
  exact ⟨x₁, x₂, z₂, I₁, I₂, hfx, hfg⟩

private theorem ret_inversion {A : Type} {x y : A} {g g' : generator}
    {I : Pos.le g.gen_next g'.gen_next} (h : ret x g = .Res y g' I) :
    y = x ∧ g' = g := by
  unfold ret at h
  cases h
  exact ⟨rfl, rfl⟩

private theorem ret_pair_inversion {A B : Type} {x₁ y₁ : A} {x₂ y₂ : B}
    {g g' : generator} {I : Pos.le g.gen_next g'.gen_next}
    (h : ret (x₁, x₂) g = .Res (y₁, y₂) g' I) :
    y₁ = x₁ ∧ y₂ = x₂ ∧ g' = g := by
  obtain ⟨hvalue, hgen⟩ := ret_inversion h
  exact ⟨congrArg Prod.fst hvalue, congrArg Prod.snd hvalue, hgen⟩

/-! ## Freshness and separation properties -/

/-- `SimplExprspec.within`. -/
def within (id : Ident) (g₁ g₂ : generator) : Prop :=
  Pos.le g₁.gen_next id ∧ Pos.lt id g₂.gen_next

/-- `SimplExprspec.gensym_within`. -/
theorem gensym_within {ty : Ctypes.type} {g₁ g₂ : generator}
    {id : Ident} {I : Pos.le g₁.gen_next g₂.gen_next}
    (h : gensym ty g₁ = .Res id g₂ I) : within id g₁ g₂ := by
  simp only [gensym] at h
  cases h
  exact ⟨Pos.le_refl _, Pos.lt_succ _⟩

/-- `SimplExprspec.within_widen`. -/
theorem within_widen {id : Ident} {g₁ g₂ g₁' g₂' : generator}
    (h : within id g₁ g₂)
    (hleft : Pos.le g₁'.gen_next g₁.gen_next)
    (hright : Pos.le g₂.gen_next g₂'.gen_next) :
    within id g₁' g₂' :=
  ⟨Pos.le_trans hleft h.1, Pos.lt_le_trans h.2 hright⟩

/-- `SimplExprspec.contained`. -/
def contained (ids : List Ident) (g₁ g₂ : generator) : Prop :=
  ∀ id, id ∈ ids → within id g₁ g₂

/-- `SimplExprspec.contained_nil`. -/
theorem contained_nil (g₁ g₂ : generator) : contained [] g₁ g₂ := by
  intro id hid
  simp at hid

/-- `SimplExprspec.contained_widen`. -/
theorem contained_widen {ids : List Ident} {g₁ g₂ g₁' g₂' : generator}
    (h : contained ids g₁ g₂)
    (hleft : Pos.le g₁'.gen_next g₁.gen_next)
    (hright : Pos.le g₂.gen_next g₂'.gen_next) :
    contained ids g₁' g₂' := by
  intro id hid
  exact within_widen (h id hid) hleft hright

/-- `SimplExprspec.contained_cons`. -/
theorem contained_cons {id : Ident} {ids : List Ident} {g₁ g₂ : generator}
    (hid : within id g₁ g₂) (hids : contained ids g₁ g₂) :
    contained (id :: ids) g₁ g₂ := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hid
  · exact hids x hx

/-- `SimplExprspec.contained_app`. -/
theorem contained_app {ids₁ ids₂ : List Ident} {g₁ g₂ : generator}
    (h₁ : contained ids₁ g₁ g₂) (h₂ : contained ids₂ g₁ g₂) :
    contained (ids₁ ++ ids₂) g₁ g₂ := by
  intro id hid
  rcases List.mem_append.mp hid with hid | hid
  · exact h₁ id hid
  · exact h₂ id hid

/-- `SimplExprspec.contained_disjoint`. -/
theorem contained_disjoint {g₁ g₂ g₃ : generator}
    {ids₁ ids₂ : List Ident} (h₁ : contained ids₁ g₁ g₂)
    (h₂ : contained ids₂ g₂ g₃) : ListDisjoint ids₁ ids₂ := by
  intro x y hx hy hxy
  subst y
  have hx₁ := h₁ x hx
  have hx₂ := h₂ x hy
  exact Pos.lt_irrefl x (Pos.lt_le_trans hx₁.2 hx₂.1)

/-- `SimplExprspec.contained_notin`. -/
theorem contained_notin {g₁ g₂ g₃ : generator} {ids : List Ident}
    {id : Ident} (hids : contained ids g₁ g₂)
    (hid : within id g₂ g₃) : id ∉ ids := by
  intro hin
  have h := hids id hin
  exact Pos.lt_irrefl id (Pos.lt_le_trans h.2 hid.1)

/-! ## Properties of destinations -/

/-- `SimplExprspec.dest_below`. -/
def dest_below : destination → generator → Prop
  | .For_set sd, g => Pos.lt (sd_temp sd) g.gen_next
  | _, _ => True

/-- `SimplExprspec.dest_below_le`. -/
theorem dest_below_le {dst : destination} {g₁ g₂ : generator}
    (hbelow : dest_below dst g₁)
    (hle : Pos.le g₁.gen_next g₂.gen_next) : dest_below dst g₂ := by
  cases dst <;> simp only [dest_below] at *
  exact Pos.lt_le_trans hbelow hle

/-- `SimplExprspec.dest_for_val_below`. -/
theorem dest_for_val_below (g : generator) : dest_below .For_val g := True.intro

/-- `SimplExprspec.dest_for_effect_below`. -/
theorem dest_for_effect_below (g : generator) : dest_below .For_effects g := True.intro

/-- `SimplExprspec.dest_for_set_base_below`. -/
theorem dest_for_set_base_below {tmp : Ident} {tycast ty : Ctypes.type}
    {g₁ g₂ : generator} (h : within tmp g₁ g₂) :
    dest_below (.For_set (.SDbase tycast ty tmp)) g₂ := h.2

/-! ## Properties of `temp_for_sd` -/

/-- `SimplExprspec.good_temp_for_sd`. -/
def good_temp_for_sd (ty : Ctypes.type) (tmp : Ident) (sd : set_destination)
    (g₁ g₂ g₃ : generator) : Prop :=
  Pos.lt (sd_temp sd) g₁.gen_next ∧
  Pos.le g₁.gen_next g₂.gen_next ∧
  Pos.le g₂.gen_next g₃.gen_next ∧
  if ty = sd_head_type sd then tmp = sd_temp sd else within tmp g₂ g₃

/-- `SimplExprspec.temp_for_sd_charact`. -/
theorem temp_for_sd_charact {ty : Ctypes.type} {tmp : Ident}
    {sd : set_destination} {g₁ g₂ g₃ : generator}
    {I : Pos.le g₂.gen_next g₃.gen_next}
    (hbelow : dest_below (.For_set sd) g₁)
    (htrans : temp_for_sd ty sd g₂ = .Res tmp g₃ I)
    (hle : Pos.le g₁.gen_next g₂.gen_next) :
    good_temp_for_sd ty tmp sd g₁ g₂ g₃ := by
  unfold temp_for_sd at htrans
  unfold good_temp_for_sd
  split at htrans <;> rename_i hty
  · cases htrans
    exact ⟨hbelow, hle, Pos.le_refl _, by simp [hty]⟩
  · have hwithin := gensym_within htrans
    exact ⟨hbelow, hle, I, by simp [hty, hwithin]⟩

/-- `SimplExprspec.dest_for_set_cons_below`. -/
theorem dest_for_set_cons_below {tycast ty : Ctypes.type} {tmp : Ident}
    {sd : set_destination} {g₁ g₂ g₃ : generator}
    (hgood : good_temp_for_sd ty tmp sd g₁ g₂ g₃) :
    dest_below (.For_set (.SDcons tycast ty tmp sd)) g₃ := by
  rcases hgood with ⟨hbelow, h₁₂, h₂₃, htemp⟩
  simp only [dest_below, sd_temp]
  split at htemp <;> rename_i hty
  · subst tmp
    exact Pos.lt_le_trans (Pos.lt_le_trans hbelow h₁₂) h₂₃
  · exact htemp.2

/-- `SimplExprspec.sd_temp_notin`. -/
theorem sd_temp_notin {sd : set_destination} {g₁ g₂ : generator}
    {ids : List Ident} (hbelow : dest_below (.For_set sd) g₁)
    (hids : contained ids g₁ g₂) : sd_temp sd ∉ ids := by
  intro hin
  have hid := hids (sd_temp sd) hin
  exact Pos.lt_irrefl _ (Pos.lt_le_trans hbelow hid.1)

/-- `SimplExprspec.used_temp_for_sd`. -/
def used_temp_for_sd (ty : Ctypes.type) (tmp : Ident)
    (sd : set_destination) : List Ident :=
  if ty = sd_head_type sd then [] else [tmp]

/-- `SimplExprspec.temp_for_sd_disj`. -/
theorem temp_for_sd_disj {tmp₁ tmp₂ : List Ident} {ty : Ctypes.type}
    {t : Ident} {sd : set_destination} {g₁ g₂ g₃ g₄ : generator}
    (hgood : good_temp_for_sd ty t sd g₁ g₂ g₃)
    (h₁ : contained tmp₁ g₁ g₂) (h₂ : contained tmp₂ g₃ g₄) :
    ListDisjoint tmp₁ (t :: tmp₂) := by
  apply ListDisjoint.cons_r (contained_disjoint h₁
    (contained_widen h₂ hgood.2.2.1 (Pos.le_refl _)))
  by_cases hty : ty = sd_head_type sd
  ·
    have ht : t = sd_temp sd := by simpa [good_temp_for_sd, hty] using hgood.2.2.2
    subst t
    exact sd_temp_notin hgood.1 h₁
  ·
    exact contained_notin h₁ (by simpa [good_temp_for_sd, hty] using hgood.2.2.2)

/-- `SimplExprspec.temp_for_sd_in`. -/
theorem temp_for_sd_in {tmp : List Ident} {ty : Ctypes.type} {t : Ident}
    {sd : set_destination} {g₁ g₂ g₃ : generator}
    (hgood : good_temp_for_sd ty t sd g₁ g₂ g₃) :
    t ∈ sd_temp sd :: used_temp_for_sd ty t sd ++ tmp := by
  unfold used_temp_for_sd
  split
  · rename_i hty
    have ht : t = sd_temp sd := by simpa [good_temp_for_sd, hty] using hgood.2.2.2
    simp [ht]
  · simp

/-- `SimplExprspec.temp_for_sd_contained`. -/
theorem temp_for_sd_contained {ty : Ctypes.type} {t : Ident}
    {sd : set_destination} {g₁ g₂ g₃ : generator}
    (hgood : good_temp_for_sd ty t sd g₁ g₂ g₃) :
    contained (used_temp_for_sd ty t sd) g₂ g₃ := by
  unfold used_temp_for_sd
  split
  · exact contained_nil _ _
  · rename_i hty
    apply contained_cons
    · simpa [good_temp_for_sd, hty] using hgood.2.2.2
    · exact contained_nil _ _

/-! ## Correctness of translation helpers -/

/-- `SimplExprspec.finish_meets_spec_1`. -/
theorem finish_meets_spec_1 {dst : destination} {sl sl' : List Clight.statement}
    {a a' : Clight.expr} (h : finish dst sl a = (sl', a')) :
    sl' = sl ++ final dst a := by
  have hfst := congrArg Prod.fst h
  cases dst <;> simpa [finish, final] using hfst.symm

/-- `SimplExprspec.finish_meets_spec_2`. -/
theorem finish_meets_spec_2 {dst : destination} {sl sl' : List Clight.statement}
    {a a' : Clight.expr} (h : finish dst sl a = (sl', a')) : a' = a := by
  have hsnd := (congrArg Prod.snd h).symm
  cases dst <;> simpa [finish] using hsnd

private theorem ret_finish_inversion {dst : destination}
    {sl₀ sl : List Clight.statement} {a₀ a : Clight.expr}
    {g g' : generator} {I : Pos.le g.gen_next g'.gen_next}
    (h : ret (finish dst sl₀ a₀) g = .Res (sl, a) g' I) :
    sl = sl₀ ++ final dst a₀ ∧ a = a₀ ∧ g' = g := by
  obtain ⟨hvalue, hgen⟩ := ret_inversion h
  exact ⟨finish_meets_spec_1 hvalue.symm, finish_meets_spec_2 hvalue.symm, hgen⟩

/-- `SimplExprspec.add_dest`. -/
def add_dest : destination → List Ident → List Ident
  | .For_set sd, tmps => sd_temp sd :: tmps
  | _, tmps => tmps

/-- `SimplExprspec.add_dest_incl`. -/
theorem add_dest_incl (dst : destination) (tmps : List Ident) :
    tmps ⊆ add_dest dst tmps := by
  cases dst <;> simp [add_dest]

/-- `SimplExprspec.tr_expr_add_dest`. -/
theorem tr_expr_add_dest {le : Clight.temp_env} {dst : destination}
    {r : Csyntax.expr} {sl : List Clight.statement} {a : Clight.expr}
    {tmps : List Ident} (h : tr_expr ce le dst r sl a tmps) :
    tr_expr ce le dst r sl a (add_dest dst tmps) :=
  tr_expr_monotone ce h (add_dest_incl dst tmps)

private theorem is_bitfield_access_aux_meets_spec
    {fn : composite_env → Ident → members → Res (Int × bitfield)}
    {id field : Ident} {g g' : generator} {bf : bitfield}
    {I : Pos.le g.gen_next g'.gen_next}
    (h : is_bitfield_access_aux ce fn id field g = .Res bf g' I) :
    ∃ co ofs, PTree.get id ce = some co ∧
      fn ce field co.co_members = .ok (ofs, bf) := by
  cases hco : PTree.get id ce with
  | none => simp [is_bitfield_access_aux, hco, error] at h
  | some co =>
      cases hfield : fn ce field co.co_members with
      | error msg => simp [is_bitfield_access_aux, hco, hfield, error] at h
      | ok result =>
          rcases result with ⟨ofs, bf'⟩
          simp only [is_bitfield_access_aux, hco, hfield, ret] at h
          cases h
          exact ⟨co, ofs, rfl, hfield⟩

/-- `SimplExprspec.is_bitfield_access_meets_spec`. -/
theorem is_bitfield_access_meets_spec {l : Clight.expr} {g g' : generator}
    {bf : bitfield} {I : Pos.le g.gen_next g'.gen_next}
    (h : is_bitfield_access ce l g = .Res bf g' I) :
    tr_is_bitfield_access ce l bf := by
  cases l <;> simp only [is_bitfield_access, tr_is_bitfield_access] at h ⊢
  all_goals try
    simp only [ret] at h
    cases h
    rfl
  rename_i record field ty
  cases hty : Clight.typeof record <;> simp only [hty] at h ⊢
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact is_bitfield_access_aux_meets_spec ce h
  · exact is_bitfield_access_aux_meets_spec ce h

/-- `SimplExprspec.transl_valof_meets_spec`. -/
theorem transl_valof_meets_spec {ty : Ctypes.type} {a b : Clight.expr}
    {g g' : generator} {sl : List Clight.statement}
    {I : Pos.le g.gen_next g'.gen_next}
    (h : transl_valof ce ty a g = .Res (sl, b) g' I) :
    ∃ tmps, tr_rvalof ce ty a sl b tmps ∧ contained tmps g g' := by
  unfold transl_valof at h
  split at h <;> rename_i hvol
  · obtain ⟨t, g₁, I₁, Irest, hgen, hrest⟩ := bind_inversion h
    obtain ⟨bf, g₂, I₂, Iret, hbf, hret⟩ := bind_inversion hrest
    simp only [ret] at hret
    cases hret
    refine ⟨[t], ?_, ?_⟩
    · exact .tr_rvalof_vol ty a t bf [t] hvol (by simp)
        (is_bitfield_access_meets_spec ce hbf)
    · apply contained_cons
      · exact within_widen (gensym_within hgen) (Pos.le_refl _) I₂
      · exact contained_nil _ _
  · simp only [ret] at h
    cases h
    exact ⟨[], .tr_rvalof_nonvol ty a [] (Bool.eq_false_iff.mpr hvol),
      contained_nil _ _⟩

private theorem contained_seq {ids₁ ids₂ : List Ident}
    {g₁ g₂ g₃ : generator}
    (h₁ : contained ids₁ g₁ g₂) (h₂ : contained ids₂ g₂ g₃)
    (h₁₂ : Pos.le g₁.gen_next g₂.gen_next)
    (h₂₃ : Pos.le g₂.gen_next g₃.gen_next) :
    contained (ids₁ ++ ids₂) g₁ g₃ :=
  contained_app
    (contained_widen h₁ (Pos.le_refl _) h₂₃)
    (contained_widen h₂ h₁₂ (Pos.le_refl _))

private theorem subset_append_left {A : Type} (xs ys : List A) : xs ⊆ xs ++ ys :=
  fun _ hx => List.mem_append_left _ hx

private theorem subset_append_right {A : Type} (xs ys : List A) : ys ⊆ xs ++ ys :=
  fun _ hy => List.mem_append_right _ hy

private theorem subset_cons_tail {A : Type} (x : A) (xs : List A) : xs ⊆ x :: xs :=
  fun _ hx => List.mem_cons_of_mem _ hx

private theorem tr_eval_value {le : Clight.temp_env} {dst : destination}
    {v : Val} {ty : Ctypes.type} {a : Clight.expr}
    (hty : Clight.typeof a = ty)
    (heval : ∀ ge e le' m, Clight.eval_expr ge e le' m a v) :
    tr_expr ce le dst (.Eval v ty) (final dst a) a (add_dest dst []) := by
  cases dst with
  | For_val =>
      exact .tr_val_value le v ty a [] hty (fun ge e le' m _ => heval ge e le' m)
  | For_effects => exact .tr_val_effect le v ty a []
  | For_set sd =>
      exact .tr_val_set le sd v ty a a [sd_temp sd] hty
        (fun ge e le' m _ => heval ge e le' m)

private def ExprTranslationSpec (r : Csyntax.expr) : Prop :=
  ∀ (dst : destination) (g : generator) (sl : List Clight.statement)
    (a : Clight.expr) (g' : generator)
    (I : Pos.le g.gen_next g'.gen_next),
    transl_expr ce dst r g = .Res (sl, a) g' I → dest_below dst g →
    ∃ tmps, (∀ le, tr_expr ce le dst r sl a (add_dest dst tmps)) ∧
      contained tmps g g'

private def ExprListTranslationSpec (rl : Csyntax.exprlist) : Prop :=
  ∀ (g : generator) (sl : List Clight.statement) (al : List Clight.expr)
    (g' : generator) (I : Pos.le g.gen_next g'.gen_next),
    transl_exprlist ce rl g = .Res (sl, al) g' I →
    ∃ tmps, (∀ le, tr_exprlist ce le rl sl al tmps) ∧ contained tmps g g'

private theorem transl_Eval_spec (v : Val) (ty : Ctypes.type) :
    ExprTranslationSpec ce (.Eval v ty) := by
  intro dst g sl a g' I h hbelow
  cases v with
  | Vundef => simp [transl_expr, error] at h
  | Vint i =>
      simp only [transl_expr] at h
      obtain ⟨hsl, ha, hg⟩ := ret_finish_inversion h
      subst sl; subst a; subst g'
      exact ⟨[], fun le => tr_eval_value ce rfl (fun _ _ _ _ => .eval_Econst_int i ty),
        contained_nil _ _⟩
  | Vlong i =>
      simp only [transl_expr] at h
      obtain ⟨hsl, ha, hg⟩ := ret_finish_inversion h
      subst sl; subst a; subst g'
      exact ⟨[], fun le => tr_eval_value ce rfl (fun _ _ _ _ => .eval_Econst_long i ty),
        contained_nil _ _⟩
  | Vfloat f =>
      simp only [transl_expr] at h
      obtain ⟨hsl, ha, hg⟩ := ret_finish_inversion h
      subst sl; subst a; subst g'
      exact ⟨[], fun le => tr_eval_value ce rfl (fun _ _ _ _ => .eval_Econst_float f ty),
        contained_nil _ _⟩
  | Vsingle f =>
      simp only [transl_expr] at h
      obtain ⟨hsl, ha, hg⟩ := ret_finish_inversion h
      subst sl; subst a; subst g'
      exact ⟨[], fun le => tr_eval_value ce rfl (fun _ _ _ _ => .eval_Econst_single f ty),
        contained_nil _ _⟩
  | Vptr b ofs => simp [transl_expr, error] at h

private theorem transl_Evar_spec (id : Ident) (ty : Ctypes.type) :
    ExprTranslationSpec ce (.Evar id ty) := by
  intro dst g sl a g' I h hbelow
  simp only [transl_expr] at h
  obtain ⟨hsl, ha, hg⟩ := ret_finish_inversion h
  subst sl; subst a; subst g'
  refine ⟨[], ?_, contained_nil _ _⟩
  intro le
  apply tr_expr_add_dest ce
  exact .tr_var le dst id ty []

private theorem transl_Efield_spec {r : Csyntax.expr} (IH : ExprTranslationSpec ce r)
    (field : Ident) (ty : Ctypes.type) : ExprTranslationSpec ce (.Efield r field ty) := by
  intro dst g sl a g' I h hbelow
  simp only [transl_expr] at h
  obtain ⟨sl₁, a₁, g₁, I₁, I₂, h₁, hret⟩ := bind_pair_inversion h
  obtain ⟨hsl, ha, hg⟩ := ret_finish_inversion hret
  subst sl; subst a; subst g'
  obtain ⟨tmps, htr, hcont⟩ := IH .For_val g sl₁ a₁ g₁ I₁ h₁
    (dest_for_val_below g)
  refine ⟨tmps, ?_, hcont⟩
  intro le
  apply tr_expr_add_dest ce
  exact .tr_field le dst r field ty sl₁ a₁ tmps (htr le)

private theorem transl_Evalof_spec {r : Csyntax.expr} (IH : ExprTranslationSpec ce r)
    (ty : Ctypes.type) : ExprTranslationSpec ce (.Evalof r ty) := by
  intro dst g sl a g' I h hbelow
  simp only [transl_expr] at h
  obtain ⟨sl₁, a₁, g₁, I₁, Irest, h₁, hrest⟩ := bind_pair_inversion h
  obtain ⟨sl₂, a₂, g₂, I₂, Iret, h₂, hret⟩ := bind_pair_inversion hrest
  obtain ⟨hsl, ha, hg⟩ := ret_finish_inversion hret
  subst sl; subst a; subst g'
  obtain ⟨tmp₁, htr₁, hc₁⟩ := IH .For_val g sl₁ a₁ g₁ I₁ h₁
    (dest_for_val_below g)
  obtain ⟨tmp₂, htr₂, hc₂⟩ := transl_valof_meets_spec ce h₂
  refine ⟨tmp₁ ++ tmp₂, ?_, contained_seq hc₁ hc₂ I₁ I₂⟩
  intro le
  apply tr_expr_add_dest ce
  exact .tr_valof le dst r ty (tmp₁ ++ tmp₂) sl₁ a₁ tmp₁ sl₂ a₂ tmp₂
    (htr₁ le) htr₂ (contained_disjoint hc₁ hc₂)
    (subset_append_left _ _) (subset_append_right _ _)

private theorem transl_Ederef_spec {r : Csyntax.expr} (IH : ExprTranslationSpec ce r)
    (ty : Ctypes.type) : ExprTranslationSpec ce (.Ederef r ty) := by
  intro dst g sl a g' I h hbelow
  simp only [transl_expr] at h
  obtain ⟨sl₁, a₁, g₁, I₁, I₂, h₁, hret⟩ := bind_pair_inversion h
  obtain ⟨hsl, ha, hg⟩ := ret_finish_inversion hret
  subst sl; subst a; subst g'
  obtain ⟨tmps, htr, hcont⟩ := IH .For_val g sl₁ a₁ g₁ I₁ h₁
    (dest_for_val_below g)
  refine ⟨tmps, ?_, hcont⟩
  intro le
  apply tr_expr_add_dest ce
  exact .tr_deref le dst r ty sl₁ a₁ tmps (htr le)

private theorem transl_Eaddrof_spec {r : Csyntax.expr} (IH : ExprTranslationSpec ce r)
    (ty : Ctypes.type) : ExprTranslationSpec ce (.Eaddrof r ty) := by
  intro dst g sl a g' I h hbelow
  simp only [transl_expr] at h
  obtain ⟨sl₁, a₁, g₁, I₁, I₂, h₁, hret⟩ := bind_pair_inversion h
  obtain ⟨hsl, ha, hg⟩ := ret_finish_inversion hret
  subst sl; subst a; subst g'
  obtain ⟨tmps, htr, hcont⟩ := IH .For_val g sl₁ a₁ g₁ I₁ h₁
    (dest_for_val_below g)
  refine ⟨tmps, ?_, hcont⟩
  intro le
  apply tr_expr_add_dest ce
  exact .tr_addrof le dst r ty tmps sl₁ a₁ (htr le)

private theorem transl_Eunop_spec {r : Csyntax.expr} (IH : ExprTranslationSpec ce r)
    (op : unary_operation) (ty : Ctypes.type) : ExprTranslationSpec ce (.Eunop op r ty) := by
  intro dst g sl a g' I h hbelow
  simp only [transl_expr] at h
  obtain ⟨sl₁, a₁, g₁, I₁, I₂, h₁, hret⟩ := bind_pair_inversion h
  obtain ⟨hsl, ha, hg⟩ := ret_finish_inversion hret
  subst sl; subst a; subst g'
  obtain ⟨tmps, htr, hcont⟩ := IH .For_val g sl₁ a₁ g₁ I₁ h₁
    (dest_for_val_below g)
  refine ⟨tmps, ?_, hcont⟩
  intro le
  apply tr_expr_add_dest ce
  exact .tr_unop le dst op r ty tmps sl₁ a₁ (htr le)

private theorem transl_Ebinop_spec {r₁ r₂ : Csyntax.expr}
    (IH₁ : ExprTranslationSpec ce r₁) (IH₂ : ExprTranslationSpec ce r₂)
    (op : binary_operation) (ty : Ctypes.type) :
    ExprTranslationSpec ce (.Ebinop op r₁ r₂ ty) := by
  intro dst g sl a g' I h hbelow
  simp only [transl_expr] at h
  obtain ⟨sl₁, a₁, g₁, I₁, Irest, h₁, hrest⟩ := bind_pair_inversion h
  obtain ⟨sl₂, a₂, g₂, I₂, Iret, h₂, hret⟩ := bind_pair_inversion hrest
  obtain ⟨hsl, ha, hg⟩ := ret_finish_inversion hret
  subst sl; subst a; subst g'
  obtain ⟨tmp₁, htr₁, hc₁⟩ := IH₁ .For_val g sl₁ a₁ g₁ I₁ h₁
    (dest_for_val_below g)
  obtain ⟨tmp₂, htr₂, hc₂⟩ := IH₂ .For_val g₁ sl₂ a₂ g₂ I₂ h₂
    (dest_for_val_below g₁)
  refine ⟨tmp₁ ++ tmp₂, ?_, contained_seq hc₁ hc₂ I₁ I₂⟩
  intro le
  apply tr_expr_add_dest ce
  exact .tr_binop le dst op r₁ r₂ ty sl₁ a₁ tmp₁ sl₂ a₂ tmp₂
    (tmp₁ ++ tmp₂) (htr₁ le) (htr₂ le) (contained_disjoint hc₁ hc₂)
    (subset_append_left _ _) (subset_append_right _ _)

private theorem transl_Ecast_spec {r : Csyntax.expr} (IH : ExprTranslationSpec ce r)
    (ty : Ctypes.type) : ExprTranslationSpec ce (.Ecast r ty) := by
  intro dst g sl a g' I h hbelow
  cases dst with
  | For_effects =>
      simp only [transl_expr] at h
      obtain ⟨tmps, htr, hcont⟩ := IH .For_effects g sl a g' I h hbelow
      exact ⟨tmps, fun le => .tr_cast_effects le r ty sl a a tmps (htr le), hcont⟩
  | For_val =>
      simp only [transl_expr] at h
      obtain ⟨sl₁, a₁, g₁, I₁, I₂, h₁, hret⟩ := bind_pair_inversion h
      obtain ⟨hsl, ha, hg⟩ := ret_finish_inversion hret
      subst sl; subst a; subst g'
      obtain ⟨tmps, htr, hcont⟩ := IH .For_val g sl₁ a₁ g₁ I₁ h₁
        (dest_for_val_below g)
      refine ⟨tmps, ?_, hcont⟩
      intro le
      simpa [final, add_dest] using
        (tr_expr.tr_cast_val (ce := ce) le .For_val r ty sl₁ a₁ tmps (htr le))
  | For_set sd =>
      simp only [transl_expr] at h
      obtain ⟨sl₁, a₁, g₁, I₁, I₂, h₁, hret⟩ := bind_pair_inversion h
      obtain ⟨hsl, ha, hg⟩ := ret_finish_inversion hret
      subst sl; subst a; subst g'
      obtain ⟨tmps, htr, hcont⟩ := IH .For_val g sl₁ a₁ g₁ I₁ h₁
        (dest_for_val_below g)
      refine ⟨tmps, ?_, hcont⟩
      intro le
      apply tr_expr_add_dest ce
      exact .tr_cast_val le (.For_set sd) r ty sl₁ a₁ tmps (htr le)

private theorem transl_Eseqand_spec {r₁ r₂ : Csyntax.expr}
    (IH₁ : ExprTranslationSpec ce r₁) (IH₂ : ExprTranslationSpec ce r₂)
    (ty : Ctypes.type) : ExprTranslationSpec ce (.Eseqand r₁ r₂ ty) := by
  intro dst g sl a g' I h hbelow
  simp only [transl_expr] at h
  obtain ⟨sl₁, a₁, g₁, I₁, Irest, h₁, hrest⟩ := bind_pair_inversion h
  obtain ⟨tmp₁, htr₁, hc₁⟩ := IH₁ .For_val g sl₁ a₁ g₁ I₁ h₁
    (dest_for_val_below g)
  cases dst with
  | For_val =>
      obtain ⟨t, g₂, I₂, Iafter, hgen, hafter⟩ := bind_inversion hrest
      obtain ⟨sl₂, a₂, g₃, I₃, Iret, h₂, hret⟩ := bind_pair_inversion hafter
      obtain ⟨hsl, ha, hg⟩ := ret_pair_inversion hret
      subst sl; subst a; subst g'
      obtain ⟨tmp₂, htr₂, hc₂⟩ := IH₂
        (.For_set (.SDbase type_bool ty t)) g₂ sl₂ a₂ g₃ I₃ h₂
        (dest_for_set_base_below (gensym_within hgen))
      have hctail : contained (t :: tmp₂) g₁ g₃ :=
        contained_cons
          (within_widen (gensym_within hgen) (Pos.le_refl _) I₃)
          (contained_widen hc₂ I₂ (Pos.le_refl _))
      refine ⟨tmp₁ ++ (t :: tmp₂), ?_, contained_seq hc₁ hctail I₁
        (Pos.le_trans I₂ I₃)⟩
      intro le
      exact .tr_seqand_val le r₁ r₂ ty sl₁ a₁ tmp₁ t sl₂ a₂
        (t :: tmp₂) (tmp₁ ++ (t :: tmp₂)) (htr₁ le) (htr₂ le)
        (contained_disjoint hc₁ hctail) (subset_append_left _ _)
        (subset_append_right _ _) (List.mem_append_right _ (List.mem_cons_self))
  | For_effects =>
      obtain ⟨sl₂, a₂, g₂, I₂, Iret, h₂, hret⟩ := bind_pair_inversion hrest
      obtain ⟨hsl, ha, hg⟩ := ret_pair_inversion hret
      subst sl; subst a; subst g'
      obtain ⟨tmp₂, htr₂, hc₂⟩ := IH₂ .For_effects g₁ sl₂ a₂ g₂ I₂ h₂
        (dest_for_effect_below g₁)
      refine ⟨tmp₁ ++ tmp₂, ?_, contained_seq hc₁ hc₂ I₁ I₂⟩
      intro le
      exact .tr_seqand_effects le r₁ r₂ ty sl₁ a₁ tmp₁ sl₂ a₂ tmp₂
        dummy_expr (tmp₁ ++ tmp₂) (htr₁ le) (htr₂ le)
        (contained_disjoint hc₁ hc₂) (subset_append_left _ _)
        (subset_append_right _ _)
  | For_set sd =>
      obtain ⟨t, g₂, I₂, Iafter, htemp, hafter⟩ := bind_inversion hrest
      obtain ⟨sl₂, a₂, g₃, I₃, Iret, h₂, hret⟩ := bind_pair_inversion hafter
      obtain ⟨hsl, ha, hg⟩ := ret_pair_inversion hret
      subst sl; subst a; subst g'
      have hgood := temp_for_sd_charact hbelow htemp I₁
      obtain ⟨tmp₂, htr₂, hc₂⟩ := IH₂
        (.For_set (.SDcons type_bool ty t sd)) g₂ sl₂ a₂ g₃ I₃ h₂
        (dest_for_set_cons_below hgood)
      let used := used_temp_for_sd ty t sd
      have hused : contained used g₁ g₂ := temp_for_sd_contained hgood
      have hcontained : contained (used ++ (tmp₁ ++ tmp₂)) g g₃ :=
        contained_app
          (contained_widen hused I₁ I₃)
          (contained_app
            (contained_widen hc₁ (Pos.le_refl _) (Pos.le_trans I₂ I₃))
            (contained_widen hc₂ (Pos.le_trans I₁ I₂) (Pos.le_refl _)))
      refine ⟨used ++ (tmp₁ ++ tmp₂), ?_, hcontained⟩
      intro le
      apply tr_expr.tr_seqand_set (ce := ce) le sd r₁ r₂ ty sl₁ a₁ tmp₁ t
        sl₂ a₂ (t :: tmp₂) dummy_expr
        (sd_temp sd :: used ++ (tmp₁ ++ tmp₂))
      · exact htr₁ le
      · exact htr₂ le
      · exact temp_for_sd_disj hgood hc₁ hc₂
      · intro x hx
        simp only [List.mem_cons, List.mem_append]
        exact Or.inr (Or.inl hx)
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact temp_for_sd_in (tmp := tmp₁ ++ tmp₂) hgood
        · simp only [List.mem_cons, List.mem_append]
          exact Or.inr (Or.inr hx)
      · exact temp_for_sd_in (tmp := tmp₁ ++ tmp₂) hgood

private theorem transl_Eseqor_spec {r₁ r₂ : Csyntax.expr}
    (IH₁ : ExprTranslationSpec ce r₁) (IH₂ : ExprTranslationSpec ce r₂)
    (ty : Ctypes.type) : ExprTranslationSpec ce (.Eseqor r₁ r₂ ty) := by
  intro dst g sl a g' I h hbelow
  simp only [transl_expr] at h
  obtain ⟨sl₁, a₁, g₁, I₁, Irest, h₁, hrest⟩ := bind_pair_inversion h
  obtain ⟨tmp₁, htr₁, hc₁⟩ := IH₁ .For_val g sl₁ a₁ g₁ I₁ h₁
    (dest_for_val_below g)
  cases dst with
  | For_val =>
      obtain ⟨t, g₂, I₂, Iafter, hgen, hafter⟩ := bind_inversion hrest
      obtain ⟨sl₂, a₂, g₃, I₃, Iret, h₂, hret⟩ := bind_pair_inversion hafter
      obtain ⟨hsl, ha, hg⟩ := ret_pair_inversion hret
      subst sl; subst a; subst g'
      obtain ⟨tmp₂, htr₂, hc₂⟩ := IH₂
        (.For_set (.SDbase type_bool ty t)) g₂ sl₂ a₂ g₃ I₃ h₂
        (dest_for_set_base_below (gensym_within hgen))
      have hctail : contained (t :: tmp₂) g₁ g₃ :=
        contained_cons
          (within_widen (gensym_within hgen) (Pos.le_refl _) I₃)
          (contained_widen hc₂ I₂ (Pos.le_refl _))
      refine ⟨tmp₁ ++ (t :: tmp₂), ?_, contained_seq hc₁ hctail I₁
        (Pos.le_trans I₂ I₃)⟩
      intro le
      exact .tr_seqor_val le r₁ r₂ ty sl₁ a₁ tmp₁ t sl₂ a₂
        (t :: tmp₂) (tmp₁ ++ (t :: tmp₂)) (htr₁ le) (htr₂ le)
        (contained_disjoint hc₁ hctail) (subset_append_left _ _)
        (subset_append_right _ _) (List.mem_append_right _ (List.mem_cons_self))
  | For_effects =>
      obtain ⟨sl₂, a₂, g₂, I₂, Iret, h₂, hret⟩ := bind_pair_inversion hrest
      obtain ⟨hsl, ha, hg⟩ := ret_pair_inversion hret
      subst sl; subst a; subst g'
      obtain ⟨tmp₂, htr₂, hc₂⟩ := IH₂ .For_effects g₁ sl₂ a₂ g₂ I₂ h₂
        (dest_for_effect_below g₁)
      refine ⟨tmp₁ ++ tmp₂, ?_, contained_seq hc₁ hc₂ I₁ I₂⟩
      intro le
      exact .tr_seqor_effects le r₁ r₂ ty sl₁ a₁ tmp₁ sl₂ a₂ tmp₂
        dummy_expr (tmp₁ ++ tmp₂) (htr₁ le) (htr₂ le)
        (contained_disjoint hc₁ hc₂) (subset_append_left _ _)
        (subset_append_right _ _)
  | For_set sd =>
      obtain ⟨t, g₂, I₂, Iafter, htemp, hafter⟩ := bind_inversion hrest
      obtain ⟨sl₂, a₂, g₃, I₃, Iret, h₂, hret⟩ := bind_pair_inversion hafter
      obtain ⟨hsl, ha, hg⟩ := ret_pair_inversion hret
      subst sl; subst a; subst g'
      have hgood := temp_for_sd_charact hbelow htemp I₁
      obtain ⟨tmp₂, htr₂, hc₂⟩ := IH₂
        (.For_set (.SDcons type_bool ty t sd)) g₂ sl₂ a₂ g₃ I₃ h₂
        (dest_for_set_cons_below hgood)
      let used := used_temp_for_sd ty t sd
      have hused : contained used g₁ g₂ := temp_for_sd_contained hgood
      have hcontained : contained (used ++ (tmp₁ ++ tmp₂)) g g₃ :=
        contained_app
          (contained_widen hused I₁ I₃)
          (contained_app
            (contained_widen hc₁ (Pos.le_refl _) (Pos.le_trans I₂ I₃))
            (contained_widen hc₂ (Pos.le_trans I₁ I₂) (Pos.le_refl _)))
      refine ⟨used ++ (tmp₁ ++ tmp₂), ?_, hcontained⟩
      intro le
      apply tr_expr.tr_seqor_set (ce := ce) le sd r₁ r₂ ty sl₁ a₁ tmp₁ t
        sl₂ a₂ (t :: tmp₂) dummy_expr
        (sd_temp sd :: used ++ (tmp₁ ++ tmp₂))
      · exact htr₁ le
      · exact htr₂ le
      · exact temp_for_sd_disj hgood hc₁ hc₂
      · intro x hx
        simp only [List.mem_cons, List.mem_append]
        exact Or.inr (Or.inl hx)
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact temp_for_sd_in (tmp := tmp₁ ++ tmp₂) hgood
        · simp only [List.mem_cons, List.mem_append]
          exact Or.inr (Or.inr hx)
      · exact temp_for_sd_in (tmp := tmp₁ ++ tmp₂) hgood

private theorem transl_Econdition_spec {r₁ r₂ r₃ : Csyntax.expr}
    (IH₁ : ExprTranslationSpec ce r₁) (IH₂ : ExprTranslationSpec ce r₂)
    (IH₃ : ExprTranslationSpec ce r₃) (ty : Ctypes.type) :
    ExprTranslationSpec ce (.Econdition r₁ r₂ r₃ ty) := by
  intro dst g sl a g' I h hbelow
  simp only [transl_expr] at h
  obtain ⟨sl₁, a₁, g₁, I₁, Irest, h₁, hrest⟩ := bind_pair_inversion h
  obtain ⟨tmp₁, htr₁, hc₁⟩ := IH₁ .For_val g sl₁ a₁ g₁ I₁ h₁
    (dest_for_val_below g)
  cases dst with
  | For_val =>
      obtain ⟨t, g₂, I₂, Iafter, hgen, hafter⟩ := bind_inversion hrest
      obtain ⟨sl₂, a₂, g₃, I₃, Imore, h₂, hmore⟩ := bind_pair_inversion hafter
      obtain ⟨sl₃, a₃, g₄, I₄, Iret, h₃, hret⟩ := bind_pair_inversion hmore
      obtain ⟨hsl, ha, hg⟩ := ret_pair_inversion hret
      subst sl; subst a; subst g'
      have hbase : dest_below (.For_set (.SDbase ty ty t)) g₂ :=
        dest_for_set_base_below (gensym_within hgen)
      obtain ⟨tmp₂, htr₂, hc₂⟩ := IH₂ (.For_set (.SDbase ty ty t))
        g₂ sl₂ a₂ g₃ I₃ h₂ hbase
      obtain ⟨tmp₃, htr₃, hc₃⟩ := IH₃ (.For_set (.SDbase ty ty t))
        g₃ sl₃ a₃ g₄ I₄ h₃ (dest_below_le hbase I₃)
      have hctail₂ : contained (t :: tmp₂) g₁ g₄ :=
        contained_cons
          (within_widen (gensym_within hgen) (Pos.le_refl _) (Pos.le_trans I₃ I₄))
          (contained_widen hc₂ I₂ I₄)
      have hctail₃ : contained (t :: tmp₃) g₁ g₄ :=
        contained_cons
          (within_widen (gensym_within hgen) (Pos.le_refl _) (Pos.le_trans I₃ I₄))
          (contained_widen hc₃ (Pos.le_trans I₂ I₃) (Pos.le_refl _))
      have hctail : contained (t :: (tmp₂ ++ tmp₃)) g₁ g₄ :=
        contained_cons
          (within_widen (gensym_within hgen) (Pos.le_refl _) (Pos.le_trans I₃ I₄))
          (contained_app (contained_widen hc₂ I₂ I₄)
            (contained_widen hc₃ (Pos.le_trans I₂ I₃) (Pos.le_refl _)))
      refine ⟨tmp₁ ++ (t :: (tmp₂ ++ tmp₃)), ?_, contained_seq hc₁ hctail I₁
        (Pos.le_trans I₂ (Pos.le_trans I₃ I₄))⟩
      intro le
      apply tr_expr.tr_condition_val (ce := ce) le r₁ r₂ r₃ ty sl₁ a₁ tmp₁
        sl₂ a₂ (t :: tmp₂) sl₃ a₃ (t :: tmp₃) t
        (tmp₁ ++ (t :: (tmp₂ ++ tmp₃)))
      · exact htr₁ le
      · exact htr₂ le
      · exact htr₃ le
      · exact contained_disjoint hc₁ hctail₂
      · exact contained_disjoint hc₁ hctail₃
      · exact subset_append_left _ _
      · intro x hx
        apply List.mem_append_right tmp₁
        rcases List.mem_cons.mp hx with rfl | hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_append_left _ hx)
      · intro x hx
        apply List.mem_append_right tmp₁
        rcases List.mem_cons.mp hx with rfl | hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_append_right _ hx)
      · exact List.mem_append_right _ List.mem_cons_self
  | For_effects =>
      obtain ⟨sl₂, a₂, g₂, I₂, Imore, h₂, hmore⟩ := bind_pair_inversion hrest
      obtain ⟨sl₃, a₃, g₃, I₃, Iret, h₃, hret⟩ := bind_pair_inversion hmore
      obtain ⟨hsl, ha, hg⟩ := ret_pair_inversion hret
      subst sl; subst a; subst g'
      obtain ⟨tmp₂, htr₂, hc₂⟩ := IH₂ .For_effects g₁ sl₂ a₂ g₂ I₂ h₂
        (dest_for_effect_below g₁)
      obtain ⟨tmp₃, htr₃, hc₃⟩ := IH₃ .For_effects g₂ sl₃ a₃ g₃ I₃ h₃
        (dest_for_effect_below g₂)
      have hc₂₃ : contained (tmp₂ ++ tmp₃) g₁ g₃ := contained_seq hc₂ hc₃ I₂ I₃
      refine ⟨tmp₁ ++ (tmp₂ ++ tmp₃), ?_, contained_seq hc₁ hc₂₃ I₁
        (Pos.le_trans I₂ I₃)⟩
      intro le
      apply tr_expr.tr_condition_effects (ce := ce) le r₁ r₂ r₃ ty sl₁ a₁ tmp₁
        sl₂ a₂ tmp₂ sl₃ a₃ tmp₃ dummy_expr (tmp₁ ++ (tmp₂ ++ tmp₃))
      · exact htr₁ le
      · exact htr₂ le
      · exact htr₃ le
      · exact contained_disjoint hc₁ (contained_widen hc₂ (Pos.le_refl _) I₃)
      · exact contained_disjoint hc₁ (contained_widen hc₃ I₂ (Pos.le_refl _))
      · exact subset_append_left _ _
      · exact (subset_append_left tmp₂ tmp₃).trans
          (subset_append_right tmp₁ (tmp₂ ++ tmp₃))
      · exact (subset_append_right tmp₂ tmp₃).trans
          (subset_append_right tmp₁ (tmp₂ ++ tmp₃))
  | For_set sd =>
      obtain ⟨t, g₂, I₂, Iafter, htemp, hafter⟩ := bind_inversion hrest
      obtain ⟨sl₂, a₂, g₃, I₃, Imore, h₂, hmore⟩ := bind_pair_inversion hafter
      obtain ⟨sl₃, a₃, g₄, I₄, Iret, h₃, hret⟩ := bind_pair_inversion hmore
      obtain ⟨hsl, ha, hg⟩ := ret_pair_inversion hret
      subst sl; subst a; subst g'
      have hgood := temp_for_sd_charact hbelow htemp I₁
      have hcons : dest_below (.For_set (.SDcons ty ty t sd)) g₂ :=
        dest_for_set_cons_below hgood
      obtain ⟨tmp₂, htr₂, hc₂⟩ := IH₂ (.For_set (.SDcons ty ty t sd))
        g₂ sl₂ a₂ g₃ I₃ h₂ hcons
      obtain ⟨tmp₃, htr₃, hc₃⟩ := IH₃ (.For_set (.SDcons ty ty t sd))
        g₃ sl₃ a₃ g₄ I₄ h₃ (dest_below_le hcons I₃)
      let used := used_temp_for_sd ty t sd
      have hused : contained used g₁ g₂ := temp_for_sd_contained hgood
      have hcontained : contained (used ++ (tmp₁ ++ (tmp₂ ++ tmp₃))) g g₄ :=
        contained_app
          (contained_widen hused I₁ (Pos.le_trans I₃ I₄))
          (contained_app
            (contained_widen hc₁ (Pos.le_refl _)
              (Pos.le_trans I₂ (Pos.le_trans I₃ I₄)))
            (contained_app
              (contained_widen hc₂ (Pos.le_trans I₁ I₂) I₄)
              (contained_widen hc₃ (Pos.le_trans I₁ (Pos.le_trans I₂ I₃))
                (Pos.le_refl _))))
      refine ⟨used ++ (tmp₁ ++ (tmp₂ ++ tmp₃)), ?_, hcontained⟩
      intro le
      apply tr_expr.tr_condition_set (ce := ce) le sd t r₁ r₂ r₃ ty sl₁ a₁ tmp₁
        sl₂ a₂ (t :: tmp₂) sl₃ a₃ (t :: tmp₃) dummy_expr
        (sd_temp sd :: used ++ (tmp₁ ++ (tmp₂ ++ tmp₃)))
      · exact htr₁ le
      · exact htr₂ le
      · exact htr₃ le
      · exact temp_for_sd_disj hgood hc₁ hc₂
      · exact temp_for_sd_disj hgood hc₁ (contained_widen hc₃ I₃ (Pos.le_refl _))
      · intro x hx
        simp only [List.mem_cons, List.mem_append]
        exact Or.inr (Or.inl hx)
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact temp_for_sd_in (tmp := tmp₁ ++ (tmp₂ ++ tmp₃)) hgood
        · simp only [List.mem_cons, List.mem_append]
          exact Or.inr (Or.inr (Or.inl hx))
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact temp_for_sd_in (tmp := tmp₁ ++ (tmp₂ ++ tmp₃)) hgood
        · simp only [List.mem_cons, List.mem_append]
          exact Or.inr (Or.inr (Or.inr hx))
      · exact temp_for_sd_in (tmp := tmp₁ ++ (tmp₂ ++ tmp₃)) hgood

private theorem transl_Eassign_spec {r₁ r₂ : Csyntax.expr}
    (IH₁ : ExprTranslationSpec ce r₁) (IH₂ : ExprTranslationSpec ce r₂)
    (ty : Ctypes.type) : ExprTranslationSpec ce (.Eassign r₁ r₂ ty) := by
  intro dst g sl a g' I h hbelow
  simp only [transl_expr] at h
  obtain ⟨sl₁, a₁, g₁, I₁, Irest, h₁, hrest⟩ := bind_pair_inversion h
  obtain ⟨sl₂, a₂, g₂, I₂, Imore, h₂, hmore⟩ := bind_pair_inversion hrest
  obtain ⟨bf, g₃, I₃, Ibranch, hbf, hbranch⟩ := bind_inversion hmore
  obtain ⟨tmp₁, htr₁, hc₁⟩ := IH₁ .For_val g sl₁ a₁ g₁ I₁ h₁
    (dest_for_val_below g)
  obtain ⟨tmp₂, htr₂, hc₂⟩ := IH₂ .For_val g₁ sl₂ a₂ g₂ I₂ h₂
    (dest_for_val_below g₁)
  have hbits := is_bitfield_access_meets_spec ce hbf
  have hc₁₂ : contained (tmp₁ ++ tmp₂) g g₂ := contained_seq hc₁ hc₂ I₁ I₂
  cases dst with
  | For_val =>
      obtain ⟨t, g₄, I₄, Iret, hgen, hret⟩ := bind_inversion hbranch
      obtain ⟨hsl, ha, hg⟩ := ret_finish_inversion hret
      subst sl; subst a; subst g'
      have hct : contained [t] g₃ g₄ := contained_cons (gensym_within hgen) (contained_nil _ _)
      have hcontained : contained ((tmp₁ ++ tmp₂) ++ [t]) g g₄ :=
        contained_seq (contained_widen hc₁₂ (Pos.le_refl _) I₃) hct
          (Pos.le_trans (Pos.le_trans I₁ I₂) I₃) I₄
      refine ⟨(tmp₁ ++ tmp₂) ++ [t], ?_, hcontained⟩
      intro le
      apply tr_expr.tr_assign_val (ce := ce) le .For_val r₁ r₂ ty sl₁ a₁ tmp₁
        sl₂ a₂ tmp₂ t ((tmp₁ ++ tmp₂) ++ [t]) (Csyntax.typeof r₁)
        (Csyntax.typeof r₂) bf
      · exact htr₁ le
      · exact htr₂ le
      · exact (subset_append_left tmp₁ tmp₂).trans (subset_append_left _ _)
      · exact (subset_append_right tmp₁ tmp₂).trans (subset_append_left _ _)
      · exact contained_disjoint hc₁ hc₂
      · exact List.mem_append_right _ List.mem_cons_self
      · exact contained_notin (contained_widen hc₁ (Pos.le_refl _)
          (Pos.le_trans I₂ I₃)) (gensym_within hgen)
      · exact contained_notin (contained_widen hc₂ I₁ I₃) (gensym_within hgen)
      · rfl
      · rfl
      · exact hbits
  | For_effects =>
      obtain ⟨hsl, ha, hg⟩ := ret_pair_inversion hbranch
      subst sl; subst a; subst g'
      refine ⟨tmp₁ ++ tmp₂, ?_, contained_widen hc₁₂ (Pos.le_refl _) I₃⟩
      intro le
      exact .tr_assign_effects le r₁ r₂ ty sl₁ a₁ tmp₁ sl₂ a₂ tmp₂ bf
        dummy_expr (tmp₁ ++ tmp₂) (htr₁ le) (htr₂ le)
        (contained_disjoint hc₁ hc₂) (subset_append_left _ _)
        (subset_append_right _ _) hbits
  | For_set sd =>
      obtain ⟨t, g₄, I₄, Iret, hgen, hret⟩ := bind_inversion hbranch
      obtain ⟨hsl, ha, hg⟩ := ret_finish_inversion hret
      subst sl; subst a; subst g'
      have hct : contained [t] g₃ g₄ := contained_cons (gensym_within hgen) (contained_nil _ _)
      have hcontained : contained ((tmp₁ ++ tmp₂) ++ [t]) g g₄ :=
        contained_seq (contained_widen hc₁₂ (Pos.le_refl _) I₃) hct
          (Pos.le_trans (Pos.le_trans I₁ I₂) I₃) I₄
      refine ⟨(tmp₁ ++ tmp₂) ++ [t], ?_, hcontained⟩
      intro le
      apply tr_expr.tr_assign_val (ce := ce) le (.For_set sd) r₁ r₂ ty sl₁ a₁ tmp₁
        sl₂ a₂ tmp₂ t (sd_temp sd :: (tmp₁ ++ tmp₂) ++ [t])
        (Csyntax.typeof r₁) (Csyntax.typeof r₂) bf
      · exact htr₁ le
      · exact htr₂ le
      · intro x hx
        exact List.mem_cons_of_mem _
          ((subset_append_left tmp₁ tmp₂).trans (subset_append_left _ _) hx)
      · intro x hx
        exact List.mem_cons_of_mem _
          ((subset_append_right tmp₁ tmp₂).trans (subset_append_left _ _) hx)
      · exact contained_disjoint hc₁ hc₂
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
      · exact contained_notin (contained_widen hc₁ (Pos.le_refl _)
          (Pos.le_trans I₂ I₃)) (gensym_within hgen)
      · exact contained_notin (contained_widen hc₂ I₁ I₃) (gensym_within hgen)
      · rfl
      · rfl
      · exact hbits

private theorem transl_Eassignop_spec {r₁ r₂ : Csyntax.expr}
    (IH₁ : ExprTranslationSpec ce r₁) (IH₂ : ExprTranslationSpec ce r₂)
    (op : binary_operation) (tyres ty : Ctypes.type) :
    ExprTranslationSpec ce (.Eassignop op r₁ r₂ tyres ty) := by
  intro dst g sl a g' I h hbelow
  simp only [transl_expr] at h
  obtain ⟨sl₁, a₁, g₁, I₁, Irest, h₁, hrest⟩ := bind_pair_inversion h
  obtain ⟨sl₂, a₂, g₂, I₂, Imore, h₂, hmore⟩ := bind_pair_inversion hrest
  obtain ⟨sl₃, a₃, g₃, I₃, Imore', h₃, hmore'⟩ := bind_pair_inversion hmore
  obtain ⟨bf, g₄, I₄, Ibranch, hbf, hbranch⟩ := bind_inversion hmore'
  obtain ⟨tmp₁, htr₁, hc₁⟩ := IH₁ .For_val g sl₁ a₁ g₁ I₁ h₁
    (dest_for_val_below g)
  obtain ⟨tmp₂, htr₂, hc₂⟩ := IH₂ .For_val g₁ sl₂ a₂ g₂ I₂ h₂
    (dest_for_val_below g₁)
  obtain ⟨tmp₃, htr₃, hc₃⟩ := transl_valof_meets_spec ce h₃
  have hbits := is_bitfield_access_meets_spec ce hbf
  have hc₁₂ : contained (tmp₁ ++ tmp₂) g g₂ := contained_seq hc₁ hc₂ I₁ I₂
  have hcbase : contained ((tmp₁ ++ tmp₂) ++ tmp₃) g g₃ :=
    contained_seq hc₁₂ hc₃ (Pos.le_trans I₁ I₂) I₃
  have hd₁₂ := contained_disjoint hc₁ hc₂
  have hd₁₃ := contained_disjoint hc₁ (contained_widen hc₃ I₂ (Pos.le_refl _))
  have hd₂₃ := contained_disjoint hc₂ hc₃
  cases dst with
  | For_val =>
      obtain ⟨t, g₅, I₅, Iret, hgen, hret⟩ := bind_inversion hbranch
      obtain ⟨hsl, ha, hg⟩ := ret_finish_inversion hret
      subst sl; subst a; subst g'
      have hct : contained [t] g₄ g₅ := contained_cons (gensym_within hgen) (contained_nil _ _)
      have hcontained : contained (((tmp₁ ++ tmp₂) ++ tmp₃) ++ [t]) g g₅ :=
        contained_seq (contained_widen hcbase (Pos.le_refl _) I₄) hct
          (Pos.le_trans (Pos.le_trans (Pos.le_trans I₁ I₂) I₃) I₄) I₅
      refine ⟨((tmp₁ ++ tmp₂) ++ tmp₃) ++ [t], ?_, hcontained⟩
      intro le
      apply tr_expr.tr_assignop_val (ce := ce) le .For_val op r₁ r₂ tyres ty sl₁ a₁ tmp₁
        sl₂ a₂ tmp₂ sl₃ a₃ tmp₃ t bf
        (((tmp₁ ++ tmp₂) ++ tmp₃) ++ [t]) (Csyntax.typeof r₁)
      · exact htr₁ le
      · exact htr₂ le
      · exact htr₃
      · exact hd₁₂
      · exact hd₁₃
      · exact hd₂₃
      · exact (subset_append_left tmp₁ tmp₂).trans
          ((subset_append_left (tmp₁ ++ tmp₂) tmp₃).trans (subset_append_left _ _))
      · exact (subset_append_right tmp₁ tmp₂).trans
          ((subset_append_left (tmp₁ ++ tmp₂) tmp₃).trans (subset_append_left _ _))
      · exact (subset_append_right (tmp₁ ++ tmp₂) tmp₃).trans (subset_append_left _ _)
      · exact List.mem_append_right _ List.mem_cons_self
      · exact contained_notin (contained_widen hc₁ (Pos.le_refl _)
          (Pos.le_trans I₂ (Pos.le_trans I₃ I₄))) (gensym_within hgen)
      · exact contained_notin (contained_widen hc₂ I₁ (Pos.le_trans I₃ I₄))
          (gensym_within hgen)
      · exact contained_notin (contained_widen hc₃ (Pos.le_trans I₁ I₂) I₄)
          (gensym_within hgen)
      · rfl
      · exact hbits
  | For_effects =>
      obtain ⟨hsl, ha, hg⟩ := ret_pair_inversion hbranch
      subst sl; subst a; subst g'
      refine ⟨(tmp₁ ++ tmp₂) ++ tmp₃, ?_, contained_widen hcbase (Pos.le_refl _) I₄⟩
      intro le
      apply tr_expr.tr_assignop_effects (ce := ce) le op r₁ r₂ tyres ty (Csyntax.typeof r₁)
        sl₁ a₁ tmp₁ sl₂ a₂ tmp₂ bf sl₃ a₃ tmp₃ dummy_expr
        ((tmp₁ ++ tmp₂) ++ tmp₃)
      · exact htr₁ le
      · exact htr₂ le
      · rfl
      · exact htr₃
      · exact hd₁₂
      · exact hd₁₃
      · exact hd₂₃
      · exact (subset_append_left tmp₁ tmp₂).trans (subset_append_left _ _)
      · exact (subset_append_right tmp₁ tmp₂).trans (subset_append_left _ _)
      · exact subset_append_right _ _
      · exact hbits
  | For_set sd =>
      obtain ⟨t, g₅, I₅, Iret, hgen, hret⟩ := bind_inversion hbranch
      obtain ⟨hsl, ha, hg⟩ := ret_finish_inversion hret
      subst sl; subst a; subst g'
      have hct : contained [t] g₄ g₅ := contained_cons (gensym_within hgen) (contained_nil _ _)
      have hcontained : contained (((tmp₁ ++ tmp₂) ++ tmp₃) ++ [t]) g g₅ :=
        contained_seq (contained_widen hcbase (Pos.le_refl _) I₄) hct
          (Pos.le_trans (Pos.le_trans (Pos.le_trans I₁ I₂) I₃) I₄) I₅
      refine ⟨((tmp₁ ++ tmp₂) ++ tmp₃) ++ [t], ?_, hcontained⟩
      intro le
      apply tr_expr.tr_assignop_val (ce := ce) le (.For_set sd) op r₁ r₂ tyres ty sl₁ a₁ tmp₁
        sl₂ a₂ tmp₂ sl₃ a₃ tmp₃ t bf
        (sd_temp sd :: ((tmp₁ ++ tmp₂) ++ tmp₃) ++ [t]) (Csyntax.typeof r₁)
      · exact htr₁ le
      · exact htr₂ le
      · exact htr₃
      · exact hd₁₂
      · exact hd₁₃
      · exact hd₂₃
      · intro x hx
        exact List.mem_cons_of_mem _ ((subset_append_left tmp₁ tmp₂).trans
          ((subset_append_left (tmp₁ ++ tmp₂) tmp₃).trans (subset_append_left _ _)) hx)
      · intro x hx
        exact List.mem_cons_of_mem _ ((subset_append_right tmp₁ tmp₂).trans
          ((subset_append_left (tmp₁ ++ tmp₂) tmp₃).trans (subset_append_left _ _)) hx)
      · intro x hx
        exact List.mem_cons_of_mem _
          ((subset_append_right (tmp₁ ++ tmp₂) tmp₃).trans (subset_append_left _ _) hx)
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
      · exact contained_notin (contained_widen hc₁ (Pos.le_refl _)
          (Pos.le_trans I₂ (Pos.le_trans I₃ I₄))) (gensym_within hgen)
      · exact contained_notin (contained_widen hc₂ I₁ (Pos.le_trans I₃ I₄))
          (gensym_within hgen)
      · exact contained_notin (contained_widen hc₃ (Pos.le_trans I₁ I₂) I₄)
          (gensym_within hgen)
      · rfl
      · exact hbits

private theorem transl_Epostincr_spec {r : Csyntax.expr} (IH : ExprTranslationSpec ce r)
    (kind : incr_or_decr) (ty : Ctypes.type) :
    ExprTranslationSpec ce (.Epostincr kind r ty) := by
  intro dst g sl a g' I h hbelow
  simp only [transl_expr] at h
  obtain ⟨sl₁, a₁, g₁, I₁, Irest, h₁, hrest⟩ := bind_pair_inversion h
  obtain ⟨bf, g₂, I₂, Ibranch, hbf, hbranch⟩ := bind_inversion hrest
  obtain ⟨tmp₁, htr₁, hc₁⟩ := IH .For_val g sl₁ a₁ g₁ I₁ h₁
    (dest_for_val_below g)
  have hbits := is_bitfield_access_meets_spec ce hbf
  cases dst with
  | For_val =>
      obtain ⟨t, g₃, I₃, Iret, hgen, hret⟩ := bind_inversion hbranch
      obtain ⟨hsl, ha, hg⟩ := ret_finish_inversion hret
      subst sl; subst a; subst g'
      have hct : contained [t] g₂ g₃ := contained_cons (gensym_within hgen) (contained_nil _ _)
      have hcontained : contained (tmp₁ ++ [t]) g g₃ :=
        contained_seq (contained_widen hc₁ (Pos.le_refl _) I₂) hct
          (Pos.le_trans I₁ I₂) I₃
      refine ⟨tmp₁ ++ [t], ?_, hcontained⟩
      intro le
      apply tr_expr.tr_postincr_val (ce := ce) le .For_val kind r ty sl₁ a₁ tmp₁ bf t
        (Csyntax.typeof r) (tmp₁ ++ [t])
      · exact htr₁ le
      · exact subset_append_left _ _
      · exact List.mem_append_right _ List.mem_cons_self
      · exact contained_notin (contained_widen hc₁ (Pos.le_refl _) I₂) (gensym_within hgen)
      · rfl
      · exact hbits
  | For_effects =>
      obtain ⟨sl₂, a₂, g₃, I₃, Iret, h₂, hret⟩ := bind_pair_inversion hbranch
      obtain ⟨hsl, ha, hg⟩ := ret_pair_inversion hret
      subst sl; subst a; subst g'
      obtain ⟨tmp₂, htr₂, hc₂⟩ := transl_valof_meets_spec ce h₂
      refine ⟨tmp₁ ++ tmp₂, ?_, contained_seq
        (contained_widen hc₁ (Pos.le_refl _) I₂) hc₂ (Pos.le_trans I₁ I₂) I₃⟩
      intro le
      exact .tr_postincr_effects le kind r ty (Csyntax.typeof r) sl₁ a₁ tmp₁ sl₂ a₂
        tmp₂ bf dummy_expr (tmp₁ ++ tmp₂) (htr₁ le) htr₂ rfl
        (subset_append_left _ _) (subset_append_right _ _)
        (contained_disjoint (contained_widen hc₁ (Pos.le_refl _) I₂) hc₂) hbits
  | For_set sd =>
      obtain ⟨t, g₃, I₃, Iret, hgen, hret⟩ := bind_inversion hbranch
      obtain ⟨hsl, ha, hg⟩ := ret_finish_inversion hret
      subst sl; subst a; subst g'
      have hct : contained [t] g₂ g₃ := contained_cons (gensym_within hgen) (contained_nil _ _)
      have hcontained : contained (tmp₁ ++ [t]) g g₃ :=
        contained_seq (contained_widen hc₁ (Pos.le_refl _) I₂) hct
          (Pos.le_trans I₁ I₂) I₃
      refine ⟨tmp₁ ++ [t], ?_, hcontained⟩
      intro le
      apply tr_expr.tr_postincr_val (ce := ce) le (.For_set sd) kind r ty sl₁ a₁ tmp₁ bf t
        (Csyntax.typeof r) (sd_temp sd :: tmp₁ ++ [t])
      · exact htr₁ le
      · intro x hx
        exact List.mem_cons_of_mem _ (List.mem_append_left _ hx)
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
      · exact contained_notin (contained_widen hc₁ (Pos.le_refl _) I₂) (gensym_within hgen)
      · rfl
      · exact hbits

private theorem transl_Ecomma_spec {r₁ r₂ : Csyntax.expr}
    (IH₁ : ExprTranslationSpec ce r₁) (IH₂ : ExprTranslationSpec ce r₂)
    (ty : Ctypes.type) : ExprTranslationSpec ce (.Ecomma r₁ r₂ ty) := by
  intro dst g sl a g' I h hbelow
  simp only [transl_expr] at h
  obtain ⟨sl₁, a₁, g₁, I₁, Irest, h₁, hrest⟩ := bind_pair_inversion h
  obtain ⟨sl₂, a₂, g₂, I₂, Iret, h₂, hret⟩ := bind_pair_inversion hrest
  obtain ⟨hsl, ha, hg⟩ := ret_pair_inversion hret
  subst sl; subst a; subst g'
  obtain ⟨tmp₁, htr₁, hc₁⟩ := IH₁ .For_effects g sl₁ a₁ g₁ I₁ h₁
    (dest_for_effect_below g)
  obtain ⟨tmp₂, htr₂, hc₂⟩ := IH₂ dst g₁ sl₂ a₂ g₂ I₂ h₂
    (dest_below_le hbelow I₁)
  refine ⟨tmp₁ ++ tmp₂, ?_, contained_seq hc₁ hc₂ I₁ I₂⟩
  intro le
  cases dst with
  | For_val =>
      exact .tr_comma le .For_val r₁ r₂ ty sl₁ a₁ tmp₁ sl₂ a₂ tmp₂
        (tmp₁ ++ tmp₂) (htr₁ le) (htr₂ le) (contained_disjoint hc₁ hc₂)
        (subset_append_left _ _) (subset_append_right _ _)
  | For_effects =>
      exact .tr_comma le .For_effects r₁ r₂ ty sl₁ a₁ tmp₁ sl₂ a₂ tmp₂
        (tmp₁ ++ tmp₂) (htr₁ le) (htr₂ le) (contained_disjoint hc₁ hc₂)
        (subset_append_left _ _) (subset_append_right _ _)
  | For_set sd =>
      apply tr_expr.tr_comma (ce := ce) le (.For_set sd) r₁ r₂ ty sl₁ a₁ tmp₁
        sl₂ a₂ (sd_temp sd :: tmp₂) (sd_temp sd :: tmp₁ ++ tmp₂)
      · exact htr₁ le
      · exact htr₂ le
      · apply ListDisjoint.cons_r (contained_disjoint hc₁ hc₂)
        exact sd_temp_notin hbelow hc₁
      · intro x hx
        exact List.mem_cons_of_mem _ (List.mem_append_left _ hx)
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_append_right _ hx)

private theorem transl_Ecall_spec {r : Csyntax.expr} {rl : Csyntax.exprlist}
    (IH₁ : ExprTranslationSpec ce r) (IH₂ : ExprListTranslationSpec ce rl)
    (ty : Ctypes.type) : ExprTranslationSpec ce (.Ecall r rl ty) := by
  intro dst g sl a g' I h hbelow
  simp only [transl_expr] at h
  obtain ⟨sl₁, a₁, g₁, I₁, Irest, h₁, hrest⟩ := bind_pair_inversion h
  obtain ⟨sl₂, al₂, g₂, I₂, Ibranch, h₂, hbranch⟩ := bind_pair_inversion hrest
  obtain ⟨tmp₁, htr₁, hc₁⟩ := IH₁ .For_val g sl₁ a₁ g₁ I₁ h₁
    (dest_for_val_below g)
  obtain ⟨tmp₂, htr₂, hc₂⟩ := IH₂ g₁ sl₂ al₂ g₂ I₂ h₂
  have hc₁₂ : contained (tmp₁ ++ tmp₂) g g₂ := contained_seq hc₁ hc₂ I₁ I₂
  cases dst with
  | For_val =>
      obtain ⟨t, g₃, I₃, Iret, hgen, hret⟩ := bind_inversion hbranch
      obtain ⟨hsl, ha, hg⟩ := ret_finish_inversion hret
      subst sl; subst a; subst g'
      have hct : contained [t] g₂ g₃ := contained_cons (gensym_within hgen) (contained_nil _ _)
      refine ⟨(tmp₁ ++ tmp₂) ++ [t], ?_, contained_seq hc₁₂ hct
        (Pos.le_trans I₁ I₂) I₃⟩
      intro le
      apply tr_expr.tr_call_val (ce := ce) le .For_val r rl ty sl₁ a₁ tmp₁ sl₂ al₂ tmp₂ t
        ((tmp₁ ++ tmp₂) ++ [t])
      · intro hfalse; cases hfalse
      · exact htr₁ le
      · exact htr₂ le
      · exact contained_disjoint hc₁ hc₂
      · exact List.mem_append_right _ List.mem_cons_self
      · exact (subset_append_left tmp₁ tmp₂).trans (subset_append_left _ _)
      · exact (subset_append_right tmp₁ tmp₂).trans (subset_append_left _ _)
  | For_effects =>
      obtain ⟨hsl, ha, hg⟩ := ret_pair_inversion hbranch
      subst sl; subst a; subst g'
      refine ⟨tmp₁ ++ tmp₂, ?_, hc₁₂⟩
      intro le
      exact .tr_call_effects le r rl ty sl₁ a₁ tmp₁ sl₂ al₂ tmp₂ dummy_expr
        (tmp₁ ++ tmp₂) (htr₁ le) (htr₂ le) (contained_disjoint hc₁ hc₂)
        (subset_append_left _ _) (subset_append_right _ _)
  | For_set sd =>
      obtain ⟨t, g₃, I₃, Iret, hgen, hret⟩ := bind_inversion hbranch
      obtain ⟨hsl, ha, hg⟩ := ret_finish_inversion hret
      subst sl; subst a; subst g'
      have hct : contained [t] g₂ g₃ := contained_cons (gensym_within hgen) (contained_nil _ _)
      refine ⟨(tmp₁ ++ tmp₂) ++ [t], ?_, contained_seq hc₁₂ hct
        (Pos.le_trans I₁ I₂) I₃⟩
      intro le
      apply tr_expr.tr_call_val (ce := ce) le (.For_set sd) r rl ty sl₁ a₁ tmp₁ sl₂ al₂ tmp₂ t
        (sd_temp sd :: (tmp₁ ++ tmp₂) ++ [t])
      · intro hfalse; cases hfalse
      · exact htr₁ le
      · exact htr₂ le
      · exact contained_disjoint hc₁ hc₂
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
      · intro x hx
        exact List.mem_cons_of_mem _
          ((subset_append_left tmp₁ tmp₂).trans (subset_append_left _ _) hx)
      · intro x hx
        exact List.mem_cons_of_mem _
          ((subset_append_right tmp₁ tmp₂).trans (subset_append_left _ _) hx)

private theorem transl_Ebuiltin_spec {rl : Csyntax.exprlist}
    (IH : ExprListTranslationSpec ce rl) (ef : ExternalFunction)
    (tyargs : List Ctypes.type) (ty : Ctypes.type) :
    ExprTranslationSpec ce (.Ebuiltin ef tyargs rl ty) := by
  intro dst g sl a g' I h hbelow
  simp only [transl_expr] at h
  obtain ⟨sl₁, al₁, g₁, I₁, Ibranch, h₁, hbranch⟩ := bind_pair_inversion h
  obtain ⟨tmp₁, htr₁, hc₁⟩ := IH g sl₁ al₁ g₁ I₁ h₁
  cases dst with
  | For_val =>
      obtain ⟨t, g₂, I₂, Iret, hgen, hret⟩ := bind_inversion hbranch
      obtain ⟨hsl, ha, hg⟩ := ret_finish_inversion hret
      subst sl; subst a; subst g'
      have hct : contained [t] g₁ g₂ := contained_cons (gensym_within hgen) (contained_nil _ _)
      refine ⟨tmp₁ ++ [t], ?_, contained_seq hc₁ hct I₁ I₂⟩
      intro le
      apply tr_expr.tr_builtin_val (ce := ce) le .For_val ef tyargs rl ty sl₁ al₁ tmp₁ t
        (tmp₁ ++ [t])
      · intro hfalse; cases hfalse
      · exact htr₁ le
      · exact List.mem_append_right _ List.mem_cons_self
      · exact subset_append_left _ _
  | For_effects =>
      obtain ⟨hsl, ha, hg⟩ := ret_pair_inversion hbranch
      subst sl; subst a; subst g'
      exact ⟨tmp₁, fun le => .tr_builtin_effects le ef tyargs rl ty sl₁ al₁ tmp₁
        dummy_expr tmp₁ (htr₁ le) (fun _ h => h), hc₁⟩
  | For_set sd =>
      obtain ⟨t, g₂, I₂, Iret, hgen, hret⟩ := bind_inversion hbranch
      obtain ⟨hsl, ha, hg⟩ := ret_finish_inversion hret
      subst sl; subst a; subst g'
      have hct : contained [t] g₁ g₂ := contained_cons (gensym_within hgen) (contained_nil _ _)
      refine ⟨tmp₁ ++ [t], ?_, contained_seq hc₁ hct I₁ I₂⟩
      intro le
      apply tr_expr.tr_builtin_val (ce := ce) le (.For_set sd) ef tyargs rl ty sl₁ al₁ tmp₁ t
        (sd_temp sd :: tmp₁ ++ [t])
      · intro hfalse; cases hfalse
      · exact htr₁ le
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
      · intro x hx
        exact List.mem_cons_of_mem _ (List.mem_append_left _ hx)
private theorem transl_Esizeof_spec (ty' ty : Ctypes.type) :
    ExprTranslationSpec ce (.Esizeof ty' ty) := by
  intro dst g sl a g' I h hbelow
  simp only [transl_expr] at h
  obtain ⟨hsl, ha, hg⟩ := ret_finish_inversion h
  subst sl; subst a; subst g'
  refine ⟨[], ?_, contained_nil _ _⟩
  intro le
  apply tr_expr_add_dest ce
  exact .tr_sizeof le dst ty' ty []

private theorem transl_Ealignof_spec (ty' ty : Ctypes.type) :
    ExprTranslationSpec ce (.Ealignof ty' ty) := by
  intro dst g sl a g' I h hbelow
  simp only [transl_expr] at h
  obtain ⟨hsl, ha, hg⟩ := ret_finish_inversion h
  subst sl; subst a; subst g'
  refine ⟨[], ?_, contained_nil _ _⟩
  intro le
  apply tr_expr_add_dest ce
  exact .tr_alignof le dst ty' ty []

private theorem transl_Eloc_spec (b : Block) (ofs : Ptrofs) (bf : bitfield)
    (ty : Ctypes.type) : ExprTranslationSpec ce (.Eloc b ofs bf ty) := by
  intro dst g sl a g' I h hbelow
  simp [transl_expr, error] at h

private theorem transl_Eparen_spec {r : Csyntax.expr} (_IH : ExprTranslationSpec ce r)
    (tycast ty : Ctypes.type) : ExprTranslationSpec ce (.Eparen r tycast ty) := by
  intro dst g sl a g' I h hbelow
  simp [transl_expr, error] at h

private theorem transl_Enil_spec : ExprListTranslationSpec ce .Enil := by
  intro g sl al g' I h
  simp only [transl_exprlist] at h
  obtain ⟨hvalue, hg⟩ := ret_inversion h
  have hsl := congrArg Prod.fst hvalue
  have hal := congrArg Prod.snd hvalue
  simp only at hsl hal
  subst sl; subst al; subst g'
  exact ⟨[], fun le => .tr_nil le [], contained_nil _ _⟩

private theorem transl_Econs_spec {r : Csyntax.expr} {rl : Csyntax.exprlist}
    (IH₁ : ExprTranslationSpec ce r) (IH₂ : ExprListTranslationSpec ce rl) :
    ExprListTranslationSpec ce (.Econs r rl) := by
  intro g sl al g' I h
  simp only [transl_exprlist] at h
  obtain ⟨sl₁, a₁, g₁, I₁, Irest, h₁, hrest⟩ := bind_pair_inversion h
  obtain ⟨sl₂, al₂, g₂, I₂, Iret, h₂, hret⟩ := bind_pair_inversion hrest
  obtain ⟨hvalue, hg⟩ := ret_inversion hret
  have hsl := congrArg Prod.fst hvalue
  have hal := congrArg Prod.snd hvalue
  simp only at hsl hal
  subst sl; subst al; subst g'
  obtain ⟨tmp₁, htr₁, hc₁⟩ := IH₁ .For_val g sl₁ a₁ g₁ I₁ h₁
    (dest_for_val_below g)
  obtain ⟨tmp₂, htr₂, hc₂⟩ := IH₂ g₁ sl₂ al₂ g₂ I₂ h₂
  refine ⟨tmp₁ ++ tmp₂, ?_, contained_seq hc₁ hc₂ I₁ I₂⟩
  intro le
  exact .tr_cons le r rl sl₁ a₁ tmp₁ sl₂ al₂ tmp₂ (tmp₁ ++ tmp₂)
    (htr₁ le) (htr₂ le) (contained_disjoint hc₁ hc₂)
    (subset_append_left _ _) (subset_append_right _ _)

mutual
  private theorem transl_expr_meets_spec_core (r : Csyntax.expr) :
      ExprTranslationSpec ce r := by
    cases r with
    | Eval v ty => exact transl_Eval_spec ce v ty
    | Evar id ty => exact transl_Evar_spec ce id ty
    | Efield r field ty =>
        exact transl_Efield_spec ce (transl_expr_meets_spec_core r) field ty
    | Evalof r ty => exact transl_Evalof_spec ce (transl_expr_meets_spec_core r) ty
    | Ederef r ty => exact transl_Ederef_spec ce (transl_expr_meets_spec_core r) ty
    | Eaddrof r ty => exact transl_Eaddrof_spec ce (transl_expr_meets_spec_core r) ty
    | Eunop op r ty => exact transl_Eunop_spec ce (transl_expr_meets_spec_core r) op ty
    | Ebinop op r₁ r₂ ty =>
        exact transl_Ebinop_spec ce (transl_expr_meets_spec_core r₁)
          (transl_expr_meets_spec_core r₂) op ty
    | Ecast r ty => exact transl_Ecast_spec ce (transl_expr_meets_spec_core r) ty
    | Eseqand r₁ r₂ ty =>
        exact transl_Eseqand_spec ce (transl_expr_meets_spec_core r₁)
          (transl_expr_meets_spec_core r₂) ty
    | Eseqor r₁ r₂ ty =>
        exact transl_Eseqor_spec ce (transl_expr_meets_spec_core r₁)
          (transl_expr_meets_spec_core r₂) ty
    | Econdition r₁ r₂ r₃ ty =>
        exact transl_Econdition_spec ce (transl_expr_meets_spec_core r₁)
          (transl_expr_meets_spec_core r₂) (transl_expr_meets_spec_core r₃) ty
    | Esizeof ty' ty => exact transl_Esizeof_spec ce ty' ty
    | Ealignof ty' ty => exact transl_Ealignof_spec ce ty' ty
    | Eassign r₁ r₂ ty =>
        exact transl_Eassign_spec ce (transl_expr_meets_spec_core r₁)
          (transl_expr_meets_spec_core r₂) ty
    | Eassignop op r₁ r₂ tyres ty =>
        exact transl_Eassignop_spec ce (transl_expr_meets_spec_core r₁)
          (transl_expr_meets_spec_core r₂) op tyres ty
    | Epostincr kind r ty =>
        exact transl_Epostincr_spec ce (transl_expr_meets_spec_core r) kind ty
    | Ecomma r₁ r₂ ty =>
        exact transl_Ecomma_spec ce (transl_expr_meets_spec_core r₁)
          (transl_expr_meets_spec_core r₂) ty
    | Ecall r rl ty =>
        exact transl_Ecall_spec ce (transl_expr_meets_spec_core r)
          (transl_exprlist_meets_spec_core rl) ty
    | Ebuiltin ef tyargs rl ty =>
        exact transl_Ebuiltin_spec ce (transl_exprlist_meets_spec_core rl) ef tyargs ty
    | Eloc b ofs bf ty => exact transl_Eloc_spec ce b ofs bf ty
    | Eparen r tycast ty =>
        exact transl_Eparen_spec ce (transl_expr_meets_spec_core r) tycast ty

  private theorem transl_exprlist_meets_spec_core (rl : Csyntax.exprlist) :
      ExprListTranslationSpec ce rl := by
    cases rl with
    | Enil => exact transl_Enil_spec ce
    | Econs r rl =>
        exact transl_Econs_spec ce (transl_expr_meets_spec_core r)
          (transl_exprlist_meets_spec_core rl)
end

/-- `SimplExprspec.transl_meets_spec`. -/
theorem transl_meets_spec :
    (∀ (r : Csyntax.expr) (dst : destination) (g : generator)
      (sl : List Clight.statement) (a : Clight.expr) (g' : generator)
      (I : Pos.le g.gen_next g'.gen_next),
      transl_expr ce dst r g = .Res (sl, a) g' I → dest_below dst g →
      ∃ tmps, (∀ le, tr_expr ce le dst r sl a (add_dest dst tmps)) ∧
        contained tmps g g') ∧
    (∀ (rl : Csyntax.exprlist) (g : generator) (sl : List Clight.statement)
      (al : List Clight.expr) (g' : generator)
      (I : Pos.le g.gen_next g'.gen_next),
      transl_exprlist ce rl g = .Res (sl, al) g' I →
      ∃ tmps, (∀ le, tr_exprlist ce le rl sl al tmps) ∧ contained tmps g g') :=
  ⟨transl_expr_meets_spec_core ce, transl_exprlist_meets_spec_core ce⟩

/-- `SimplExprspec.transl_expr_meets_spec`. -/
theorem transl_expr_meets_spec {r : Csyntax.expr} {dst : destination}
    {g g' : generator} {sl : List Clight.statement} {a : Clight.expr}
    {I : Pos.le g.gen_next g'.gen_next}
    (h : transl_expr ce dst r g = .Res (sl, a) g' I)
    (hbelow : dest_below dst g) :
    ∃ tmps, ∀ ge e le m, tr_top ce ge e le m dst r sl a tmps := by
  obtain ⟨tmps, htr, hcont⟩ := (transl_meets_spec ce).1 r dst g sl a g' I h hbelow
  exact ⟨add_dest dst tmps, fun ge e le m => .tr_top_base dst r sl a
    (add_dest dst tmps) (htr le)⟩

/-- `SimplExprspec.transl_expression_meets_spec`. -/
theorem transl_expression_meets_spec {r : Csyntax.expr} {g g' : generator}
    {s : Clight.statement} {a : Clight.expr}
    {I : Pos.le g.gen_next g'.gen_next}
    (h : transl_expression ce r g = .Res (s, a) g' I) :
    tr_expression ce r s a := by
  unfold transl_expression at h
  obtain ⟨sl, a₀, g₁, I₁, Iret, h₁, hret⟩ := bind_pair_inversion h
  obtain ⟨hs, ha, hg⟩ := ret_pair_inversion hret
  subst s; subst a; subst g'
  obtain ⟨tmps, hspec⟩ := transl_expr_meets_spec ce h₁ (dest_for_val_below g)
  exact .tr_expression_intro r sl a₀ tmps hspec

/-- `SimplExprspec.transl_expr_stmt_meets_spec`. -/
theorem transl_expr_stmt_meets_spec {r : Csyntax.expr} {g g' : generator}
    {s : Clight.statement} {I : Pos.le g.gen_next g'.gen_next}
    (h : transl_expr_stmt ce r g = .Res s g' I) : tr_expr_stmt ce r s := by
  unfold transl_expr_stmt at h
  obtain ⟨sl, a, g₁, I₁, Iret, h₁, hret⟩ := bind_pair_inversion h
  obtain ⟨hs, hg⟩ := ret_inversion hret
  subst s; subst g'
  obtain ⟨tmps, hspec⟩ := transl_expr_meets_spec ce h₁ (dest_for_effect_below g)
  exact .tr_expr_stmt_intro r sl a tmps hspec

/-- `SimplExprspec.transl_if_meets_spec`. -/
theorem transl_if_meets_spec {r : Csyntax.expr} {s₁ s₂ s : Clight.statement}
    {g g' : generator} {I : Pos.le g.gen_next g'.gen_next}
    (h : transl_if ce r s₁ s₂ g = .Res s g' I) : tr_if ce r s₁ s₂ s := by
  unfold transl_if at h
  obtain ⟨sl, a, g₁, I₁, Iret, h₁, hret⟩ := bind_pair_inversion h
  obtain ⟨hs, hg⟩ := ret_inversion hret
  subst s; subst g'
  obtain ⟨tmps, hspec⟩ := transl_expr_meets_spec ce h₁ (dest_for_val_below g)
  exact .tr_if_intro r s₁ s₂ sl a tmps hspec

private theorem is_Sskip_eq {s : Csyntax.statement} (h : is_Sskip s = true) :
    s = .Sskip := by
  cases s <;> simp [is_Sskip] at h ⊢

private theorem is_Sskip_ne {s : Csyntax.statement} (h : ¬ is_Sskip s = true) :
    s ≠ .Sskip := by
  intro hs
  subst s
  exact h rfl

private def StmtTranslationSpec (s : Csyntax.statement) : Prop :=
  ∀ (g : generator) (ts : Clight.statement) (g' : generator)
    (I : Pos.le g.gen_next g'.gen_next),
    transl_stmt ce s g = .Res ts g' I → tr_stmt ce s ts

private def LblTranslationSpec (ls : Csyntax.labeled_statements) : Prop :=
  ∀ (g : generator) (tls : Clight.labeled_statements) (g' : generator)
    (I : Pos.le g.gen_next g'.gen_next),
    transl_lblstmt ce ls g = .Res tls g' I → tr_lblstmts ce ls tls

mutual
  private theorem transl_stmt_meets_spec_core (source : Csyntax.statement) :
      StmtTranslationSpec ce source := by
    intro g ts g' I h
    cases source with
    | Sskip =>
        simp only [transl_stmt] at h
        obtain ⟨hts, hg⟩ := ret_inversion h
        subst ts
        exact .tr_skip
    | Sdo r =>
        simp only [transl_stmt] at h
        exact .tr_do r ts (transl_expr_stmt_meets_spec ce h)
    | Ssequence s₁ s₂ =>
        simp only [transl_stmt] at h
        obtain ⟨ts₁, g₁, I₁, Irest, h₁, hrest⟩ := bind_inversion h
        obtain ⟨ts₂, g₂, I₂, Iret, h₂, hret⟩ := bind_inversion hrest
        obtain ⟨hts, hg⟩ := ret_inversion hret
        subst ts
        exact .tr_seq s₁ s₂ ts₁ ts₂
          (transl_stmt_meets_spec_core s₁ g ts₁ g₁ I₁ h₁)
          (transl_stmt_meets_spec_core s₂ g₁ ts₂ g₂ I₂ h₂)
    | Sifthenelse r s₁ s₂ =>
        simp only [transl_stmt] at h
        obtain ⟨ts₁, g₁, I₁, Irest, h₁, hrest⟩ := bind_inversion h
        obtain ⟨ts₂, g₂, I₂, Imore, h₂, hmore⟩ := bind_inversion hrest
        obtain ⟨scond, a, g₃, I₃, Ibranch, hcond, hbranch⟩ := bind_pair_inversion hmore
        split at hbranch <;> rename_i hskip
        · obtain ⟨hts, hg⟩ := ret_inversion hbranch
          subst ts
          have hs := Bool.and_eq_true_iff.mp hskip
          have hs₁ : s₁ = .Sskip := is_Sskip_eq hs.1
          have hs₂ : s₂ = .Sskip := is_Sskip_eq hs.2
          subst s₁; subst s₂
          exact .tr_ifthenelse_empty r scond a (transl_expression_meets_spec ce hcond)
        · obtain ⟨hts, hg⟩ := ret_inversion hbranch
          subst ts
          exact .tr_ifthenelse r s₁ s₂ scond a ts₁ ts₂
            (transl_expression_meets_spec ce hcond)
            (transl_stmt_meets_spec_core s₁ g ts₁ g₁ I₁ h₁)
            (transl_stmt_meets_spec_core s₂ g₁ ts₂ g₂ I₂ h₂)
    | Swhile r body =>
        simp only [transl_stmt] at h
        obtain ⟨scond, g₁, I₁, Irest, hcond, hrest⟩ := bind_inversion h
        obtain ⟨tbody, g₂, I₂, Iret, hbody, hret⟩ := bind_inversion hrest
        obtain ⟨hts, hg⟩ := ret_inversion hret
        subst ts
        exact .tr_while r body scond tbody (transl_if_meets_spec ce hcond)
          (transl_stmt_meets_spec_core body g₁ tbody g₂ I₂ hbody)
    | Sdowhile r body =>
        simp only [transl_stmt] at h
        obtain ⟨scond, g₁, I₁, Irest, hcond, hrest⟩ := bind_inversion h
        obtain ⟨tbody, g₂, I₂, Iret, hbody, hret⟩ := bind_inversion hrest
        obtain ⟨hts, hg⟩ := ret_inversion hret
        subst ts
        exact .tr_dowhile r body scond tbody (transl_if_meets_spec ce hcond)
          (transl_stmt_meets_spec_core body g₁ tbody g₂ I₂ hbody)
    | Sfor init cond iter body =>
        simp only [transl_stmt] at h
        obtain ⟨tinit, g₁, I₁, Irest, hinit, hrest⟩ := bind_inversion h
        obtain ⟨tcond, g₂, I₂, Imore, hcond, hmore⟩ := bind_inversion hrest
        obtain ⟨titer, g₃, I₃, Imore', hiter, hmore'⟩ := bind_inversion hmore
        obtain ⟨tbody, g₄, I₄, Ibranch, hbody, hbranch⟩ := bind_inversion hmore'
        split at hbranch <;> rename_i hskip
        · obtain ⟨hts, hg⟩ := ret_inversion hbranch
          subst ts
          have hinitEq : init = .Sskip := is_Sskip_eq hskip
          subst init
          exact .tr_for_1 cond iter body tcond titer tbody (transl_if_meets_spec ce hcond)
            (transl_stmt_meets_spec_core iter g₂ titer g₃ I₃ hiter)
            (transl_stmt_meets_spec_core body g₃ tbody g₄ I₄ hbody)
        · obtain ⟨hts, hg⟩ := ret_inversion hbranch
          subst ts
          exact .tr_for_2 init cond iter body tcond tinit titer tbody (is_Sskip_ne hskip)
            (transl_if_meets_spec ce hcond)
            (transl_stmt_meets_spec_core init g tinit g₁ I₁ hinit)
            (transl_stmt_meets_spec_core iter g₂ titer g₃ I₃ hiter)
            (transl_stmt_meets_spec_core body g₃ tbody g₄ I₄ hbody)
    | Sbreak =>
        simp only [transl_stmt] at h
        obtain ⟨hts, hg⟩ := ret_inversion h
        subst ts
        exact .tr_break
    | Scontinue =>
        simp only [transl_stmt] at h
        obtain ⟨hts, hg⟩ := ret_inversion h
        subst ts
        exact .tr_continue
    | Sreturn result =>
        cases result with
        | none =>
            simp only [transl_stmt] at h
            obtain ⟨hts, hg⟩ := ret_inversion h
            subst ts
            exact .tr_return_none
        | some r =>
            simp only [transl_stmt] at h
            obtain ⟨sret, a, g₁, I₁, Iret, hretExpr, hret⟩ := bind_pair_inversion h
            obtain ⟨hts, hg⟩ := ret_inversion hret
            subst ts
            exact .tr_return_some r sret a (transl_expression_meets_spec ce hretExpr)
    | Sswitch r cases =>
        simp only [transl_stmt] at h
        obtain ⟨sarg, a, g₁, I₁, Irest, harg, hrest⟩ := bind_pair_inversion h
        obtain ⟨tcases, g₂, I₂, Iret, hcases, hret⟩ := bind_inversion hrest
        obtain ⟨hts, hg⟩ := ret_inversion hret
        subst ts
        exact .tr_switch r cases sarg a tcases (transl_expression_meets_spec ce harg)
          (transl_lblstmt_meets_spec_core cases g₁ tcases g₂ I₂ hcases)
    | Slabel label body =>
        simp only [transl_stmt] at h
        obtain ⟨tbody, g₁, I₁, Iret, hbody, hret⟩ := bind_inversion h
        obtain ⟨hts, hg⟩ := ret_inversion hret
        subst ts
        exact .tr_label label body tbody
          (transl_stmt_meets_spec_core body g tbody g₁ I₁ hbody)
    | Sgoto label =>
        simp only [transl_stmt] at h
        obtain ⟨hts, hg⟩ := ret_inversion h
        subst ts
        exact .tr_goto label

  private theorem transl_lblstmt_meets_spec_core (source : Csyntax.labeled_statements) :
      LblTranslationSpec ce source := by
    intro g ts g' I h
    cases source with
    | LSnil =>
        simp only [transl_lblstmt] at h
        obtain ⟨hts, hg⟩ := ret_inversion h
        subst ts
        exact .tr_ls_nil
    | LScons key body tail =>
        simp only [transl_lblstmt] at h
        obtain ⟨tbody, g₁, I₁, Irest, hbody, hrest⟩ := bind_inversion h
        obtain ⟨ttail, g₂, I₂, Iret, htail, hret⟩ := bind_inversion hrest
        obtain ⟨hts, hg⟩ := ret_inversion hret
        subst ts
        exact .tr_ls_cons key body tail tbody ttail
          (transl_stmt_meets_spec_core body g tbody g₁ I₁ hbody)
          (transl_lblstmt_meets_spec_core tail g₁ ttail g₂ I₂ htail)
end

/-- `SimplExprspec.transl_stmt_meets_spec`. -/
theorem transl_stmt_meets_spec {s : Csyntax.statement} {g g' : generator}
    {ts : Clight.statement} {I : Pos.le g.gen_next g'.gen_next}
    (h : transl_stmt ce s g = .Res ts g' I) : tr_stmt ce s ts :=
  transl_stmt_meets_spec_core ce s g ts g' I h

/-- `SimplExprspec.transl_lblstmt_meets_spec`. -/
theorem transl_lblstmt_meets_spec {s : Csyntax.labeled_statements} {g g' : generator}
    {ts : Clight.labeled_statements} {I : Pos.le g.gen_next g'.gen_next}
    (h : transl_lblstmt ce s g = .Res ts g' I) : tr_lblstmts ce s ts :=
  transl_lblstmt_meets_spec_core ce s g ts g' I h

/-! ## Relational transformation of functions and fundefs -/

/-- `SimplExprspec.tr_function`. -/
inductive tr_function : Csyntax.function → Clight.function → Prop where
  | tr_function_intro (f : Csyntax.function) (tf : Clight.function)
      (hbody : tr_stmt ce f.fn_body tf.fn_body)
      (hreturn : tf.fn_return = f.fn_return)
      (hcallconv : tf.fn_callconv = f.fn_callconv)
      (hparams : tf.fn_params = f.fn_params)
      (hvars : tf.fn_vars = f.fn_vars) : tr_function f tf

/-- `SimplExprspec.transl_function_spec`. -/
theorem transl_function_spec [FreshIdentOracle] {f : Csyntax.function}
    {tf : Clight.function} (h : transl_function ce f = .ok tf) :
    tr_function ce f tf := by
  unfold transl_function at h
  cases htrans : transl_stmt ce f.fn_body (initial_generator ()) with
  | Err msg => simp [htrans] at h
  | Res body g' I =>
      simp only [htrans] at h
      cases h
      exact .tr_function_intro f
        { fn_return := f.fn_return
          fn_callconv := f.fn_callconv
          fn_params := f.fn_params
          fn_vars := f.fn_vars
          fn_temps := g'.gen_trail
          fn_body := body }
        (transl_stmt_meets_spec ce htrans) rfl rfl rfl rfl

end Spec

/-- `SimplExprspec.tr_fundef`. -/
inductive tr_fundef (p : Csyntax.program) : Csyntax.fundef → Clight.fundef → Prop where
  | tr_internal (f : Csyntax.function) (tf : Clight.function)
      (h : tr_function p.prog_comp_env f tf) :
      tr_fundef p (.Internal f) (.Internal tf)
  | tr_external (ef : ExternalFunction) (targs : List Ctypes.type)
      (tres : Ctypes.type) (cconv : CallingConvention) :
      tr_fundef p (.External ef targs tres cconv) (.External ef targs tres cconv)

/-- `SimplExprspec.transl_fundef_spec`. -/
theorem transl_fundef_spec [FreshIdentOracle] {p : Csyntax.program}
    {fd : Csyntax.fundef} {tfd : Clight.fundef}
    (h : transl_fundef p.prog_comp_env fd = .ok tfd) : tr_fundef p fd tfd := by
  cases fd with
  | Internal f =>
      simp only [transl_fundef] at h
      cases hfun : transl_function p.prog_comp_env f with
      | error msg => simp [hfun] at h
      | ok tf =>
          simp only [hfun] at h
          cases h
          exact .tr_internal f tf (transl_function_spec p.prog_comp_env hfun)
  | External ef targs tres cconv =>
      simp only [transl_fundef] at h
      cases h
      exact .tr_external ef targs tres cconv

end SimplExprspec
end LCC
