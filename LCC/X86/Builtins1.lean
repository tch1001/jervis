/-
  LCC — Lean C Compiler
  Port of CompCert `x86/Builtins1.v` — platform-specific built-in functions
  for x86: just `__builtin_fmin`/`__builtin_fmax` over doubles, with their
  name table, signatures, and semantics.
-/
import LCC.Common.Builtins0

namespace LCC

open Typ Xtype

/-- Builtins1.v (x86) `platform_builtin`. `eq_platform_builtin` is the
    derived `DecidableEq` instance. -/
inductive platform_builtin : Type where
  | BI_fmin
  | BI_fmax
  deriving DecidableEq

/-- Builtins1.v (x86) `platform_builtin_table`. -/
def platform_builtin_table : List (String × platform_builtin) :=
  [ ("__builtin_fmin", .BI_fmin)
  , ("__builtin_fmax", .BI_fmax)
  ]

/-- Builtins1.v (x86) `platform_builtin_sig`. -/
def platform_builtin_sig (b : platform_builtin) : Signature :=
  match b with
  | .BI_fmin | .BI_fmax => ⟨[Xfloat, Xfloat], Xfloat, cc_default⟩

/-- Builtins1.v (x86) `platform_builtin_sem`. `Float.compare` returning
    `none` means "unordered" (NaN), in which case the second argument is
    returned, as in CompCert. -/
def platform_builtin_sem (b : platform_builtin) :
    builtin_sem (platform_builtin_sig b).sig_res :=
  match b with
  | .BI_fmin =>
      mkbuiltin_n2t Tfloat Tfloat Xfloat
        (fun f1 f2 => match Float.compare f1 f2 with
          | some .lt => f1
          | some .eq | some .gt | none => f2)
  | .BI_fmax =>
      mkbuiltin_n2t Tfloat Tfloat Xfloat
        (fun f1 f2 => match Float.compare f1 f2 with
          | some .gt => f1
          | some .eq | some .lt | none => f2)

end LCC
