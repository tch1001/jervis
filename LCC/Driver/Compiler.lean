/-
  LCC — Lean C Compiler
  Port of CompCert `driver/Compiler.v`: whole-compiler composition and its
  semantic-preservation theorem.

  The extracted Coq compiler receives its pretty-printers from OCaml.  Lean
  makes that executable dependency explicit through `CompilerPrinters`.
-/

import LCC.Cfrontend.Cexec
import LCC.Cfrontend.Clight
import LCC.Cfrontend.Cshmgenproof
import LCC.Cfrontend.Cminorgenproof
import LCC.Backend.Cminor
import LCC.Backend.RTL
import LCC.Backend.LTL
import LCC.Backend.Mach
import LCC.Common.Linking
import LCC.Cfrontend.Initializers
import LCC.Cfrontend.SimplExpr
import LCC.Cfrontend.SimplExprproof
import LCC.Cfrontend.SimplLocals
import LCC.Cfrontend.SimplLocalsproof
import LCC.Cfrontend.Cshmgen
import LCC.Cfrontend.Cminorgen
import LCC.Backend.Selection
import LCC.Backend.RTLgen
import LCC.Backend.Tailcall
import LCC.Backend.Inlining
import LCC.Backend.Renumber
import LCC.Backend.Constprop
import LCC.Backend.CSE
import LCC.Backend.Deadcode
import LCC.Backend.Unusedglob
import LCC.Backend.Allocation
import LCC.Backend.Tunneling
import LCC.Backend.Linearize
import LCC.Backend.CleanupLabels
import LCC.Backend.Debugvar
import LCC.Backend.Stacking
import LCC.X86.Asmgen
import LCC.Backend.Selectionproof
import LCC.Backend.RTLgenproof
import LCC.Backend.Tailcallproof
import LCC.Backend.Inliningproof
import LCC.Backend.Renumberproof
import LCC.Backend.Constpropproof
import LCC.Backend.CSEproof
import LCC.Backend.Deadcodeproof
import LCC.Backend.Unusedglobproof
import LCC.Backend.Allocproof
import LCC.Backend.Tunnelingproof
import LCC.Backend.Linearizeproof
import LCC.Backend.CleanupLabelsproof
import LCC.Backend.Debugvarproof
import LCC.Backend.Stackingproof
import LCC.X86.Asmgenproof1

namespace LCC
namespace Compiler

/-- Constructive replacement for the five extraction-only pretty-printer
parameters in `Compiler.v`. -/
class CompilerPrinters : Type where
  printClight : Clight.program → Unit
  printCminor : Cminor.program → Unit
  printRTL : Int → RTL.program → Unit
  printLTL : LTL.program → Unit
  printMach : Mach.program → Unit

/-- `Compiler.print_Clight`. -/
def print_Clight [p : CompilerPrinters] : Clight.program → Unit := p.printClight

/-- `Compiler.print_Cminor`. -/
def print_Cminor [p : CompilerPrinters] : Cminor.program → Unit := p.printCminor

/-- `Compiler.print_RTL`. -/
def print_RTL [p : CompilerPrinters] : Int → RTL.program → Unit := p.printRTL

/-- `Compiler.print_LTL`. -/
def print_LTL [p : CompilerPrinters] : LTL.program → Unit := p.printLTL

/-- `Compiler.print_Mach`. -/
def print_Mach [p : CompilerPrinters] : Mach.program → Unit := p.printMach

/-- `Compiler.apply_total`. -/
def apply_total {A B : Type} (x : Res A) (f : A → B) : Res B :=
  match x with
  | .error msg => .error msg
  | .ok value => .ok (f value)

/-- `Compiler.apply_partial`. -/
def apply_partial {A B : Type} (x : Res A) (f : A → Res B) : Res B :=
  match x with
  | .error msg => .error msg
  | .ok value => f value

/-- `Compiler.print`. -/
def print {A : Type} (printer : A → Unit) (prog : A) : A :=
  let _ := printer prog
  prog

/-- `Compiler.time`.  Timing is supplied by the eventual runtime driver. -/
def time {A B : Type} (_name : String) (f : A → B) : A → B := f

/-- `Compiler.total_if`. -/
def total_if {A : Type} (flag : Unit → Bool) (f : A → A) (prog : A) : A :=
  if flag () then f prog else prog

/-- `Compiler.partial_if`. -/
def partial_if {A : Type} (flag : Unit → Bool) (f : A → Res A)
    (prog : A) : Res A :=
  if flag () then f prog else .ok prog

/-! ## Executable compiler pipeline -/

/-- `Compiler.transf_rtl_program`. -/
def transf_rtl_program [CompilerPrinters] [CompilerOptions]
    [SelectOp.SymbolRelocationOracle] [Inlining.InliningOracle]
    [Linearize.EnumerationOracle] [Allocation.RegallocOracle]
    (prog : RTL.program) : Res Asm.program := do
  let p₀ := print (print_RTL 0) prog
  let p₁ := total_if optim_tailcalls Tailcall.transf_program p₀
  let p₁ := print (print_RTL 1) p₁
  let p₂ ← Inlining.transf_program p₁
  let p₂ := print (print_RTL 2) p₂
  let p₃ := Renumber.transf_program p₂
  let p₃ := print (print_RTL 3) p₃
  let p₄ := total_if optim_constprop Constprop.transf_program p₃
  let p₄ := print (print_RTL 4) p₄
  let p₅ := total_if optim_constprop Renumber.transf_program p₄
  let p₅ := print (print_RTL 5) p₅
  let p₆ ← partial_if optim_CSE CSE.transf_program p₅
  let p₆ := print (print_RTL 6) p₆
  let p₇ ← partial_if optim_redundancy Deadcode.transf_program p₆
  let p₇ := print (print_RTL 7) p₇
  let p₈ ← Unusedglob.transform_program p₇
  let p₈ := print (print_RTL 8) p₈
  let p₉ ← Allocation.transf_program p₈
  let p₉ := print print_LTL p₉
  let p₁₀ := Tunneling.tunnel_program p₉
  let p₁₁ ← Linearize.transf_program p₁₀
  let p₁₂ := CleanupLabels.transf_program p₁₁
  let p₁₃ ← partial_if debug Debugvar.transf_program p₁₂
  let p₁₄ ← Stacking.transf_program p₁₃
  let p₁₄ := print print_Mach p₁₄
  Asmgen.transf_program p₁₄

/-- `Compiler.transf_cminor_program`. -/
def transf_cminor_program [CompilerPrinters] [CompilerOptions]
    [SelectOp.SymbolRelocationOracle] [Selection.IfConversionHeuristic]
    [RTLgen.BranchPredictionOracle] [Inlining.InliningOracle]
    [Linearize.EnumerationOracle] [Allocation.RegallocOracle]
    (prog : Cminor.program) : Res Asm.program := do
  let p₀ := print print_Cminor prog
  let p₁ ← Selection.sel_program p₀
  let p₂ ← RTLgen.transl_program p₁
  transf_rtl_program p₂

/-- `Compiler.transf_clight_program`. -/
def transf_clight_program [CompilerPrinters] [CompilerOptions]
    [SelectOp.SymbolRelocationOracle] [Selection.IfConversionHeuristic]
    [RTLgen.BranchPredictionOracle] [Inlining.InliningOracle]
    [Linearize.EnumerationOracle] [Allocation.RegallocOracle]
    (prog : Clight.program) : Res Asm.program := do
  let p₀ := print print_Clight prog
  let p₁ ← SimplLocals.transf_program p₀
  let p₂ ← Cshmgen.transl_program p₁
  let p₃ ← Cminorgen.transl_program p₂
  transf_cminor_program p₃

/-- `Compiler.transf_c_program`. -/
def transf_c_program [CompilerPrinters] [CompilerOptions]
    [SimplExpr.FreshIdentOracle] [SelectOp.SymbolRelocationOracle]
    [Selection.IfConversionHeuristic] [RTLgen.BranchPredictionOracle]
    [Inlining.InliningOracle] [Linearize.EnumerationOracle]
    [Allocation.RegallocOracle] (prog : Csyntax.program) : Res Asm.program := do
  let p₀ ← SimplExpr.transl_program prog
  transf_clight_program p₀

/-- `Compiler.transl_init`. -/
def transl_init := Initializers.transl_init

/-- `Compiler.cexec_do_step`. -/
def cexec_do_step := Cexec.do_step

/-- `Compiler.print_identity`. -/
theorem print_identity {A : Type} (printer : A → Unit) (prog : A) :
    print printer prog = prog := by
  simp [print]

/-- `Compiler.compose_print_identity`. -/
theorem compose_print_identity {A : Type} (x : Res A) (printer : A → Unit) :
    apply_total x (print printer) = x := by
  cases x <;> simp [apply_total, print]

/-- `Compiler.match_if`. -/
def match_if {A : Type} (flag : Unit → Bool) (rel : A → A → Prop) :
    A → A → Prop :=
  if flag () then rel else Eq

/-- `Compiler.total_if_match`. -/
theorem total_if_match {A : Type} (flag : Unit → Bool) (f : A → A)
    (rel : A → A → Prop) (prog : A) (hrel : ∀ p, rel p (f p)) :
    match_if flag rel prog (total_if flag f prog) := by
  simp only [match_if, total_if]
  split <;> simp_all

/-- `Compiler.partial_if_match`. -/
theorem partial_if_match {A : Type} (flag : Unit → Bool) (f : A → Res A)
    (rel : A → A → Prop) (prog tprog : A)
    (hrel : ∀ p tp, f p = .ok tp → rel p tp)
    (htrans : partial_if flag f prog = .ok tprog) :
    match_if flag rel prog tprog := by
  simp only [match_if, partial_if] at htrans ⊢
  split <;> simp_all

/-- `Compiler.TransfIfLink`. -/
instance TransfIfLink {A : Type} [Linker A] (flag : Unit → Bool)
    (transf : A → A → Prop) [TransfLink transf] :
    TransfLink (match_if flag transf) where
  transf_link := by
    unfold match_if
    split
    · exact TransfLink.transf_link
    · intro p₁ p₂ tp₁ tp₂ p hlink h₁ h₂
      subst tp₁
      subst tp₂
      exact ⟨p, hlink, rfl⟩

private def compilerPass {A B : Type} [la : Linker A] [lb : Linker B]
    (rel : A → B → Prop) [hlink : TransfLink rel] :
    Pass (Language_gen A la) (Language_gen B lb) where
  pass_match := rel
  pass_match_link := hlink

private instance rtlgenMatchLink [RTLgen.BranchPredictionOracle] :
    TransfLink RTLgenproof.match_prog := by
  unfold RTLgenproof.match_prog RTLgen.transl_fundef
  infer_instance

private instance cminorgenMatchLink : TransfLink Cminorgenproof.match_prog := by
  unfold Cminorgenproof.match_prog Cminorgen.transl_fundef
  infer_instance

private instance tailcallMatchLink : TransfLink Tailcallproof.match_prog := by
  unfold Tailcallproof.match_prog Tailcall.transf_fundef
  infer_instance

private instance inliningMatchLink [Inlining.InliningOracle] :
    TransfLink Inliningproof.match_prog := by
  unfold Inliningproof.match_prog Inlining.transf_fundef
  infer_instance

private instance renumberMatchLink : TransfLink Renumberproof.match_prog := by
  unfold Renumberproof.match_prog Renumber.transf_fundef
  infer_instance

private instance constpropMatchLink [CompilerOptions]
    [SelectOp.SymbolRelocationOracle] :
    TransfLink Constpropproof.match_prog := by
  unfold Constpropproof.match_prog Constprop.transf_fundef
  infer_instance

private instance cseMatchLink [CompilerOptions] :
    TransfLink CSEproof.match_prog := by
  unfold CSEproof.match_prog CSE.transf_fundef
  infer_instance

private instance deadcodeMatchLink [CompilerOptions] :
    TransfLink Deadcodeproof.match_prog := by
  unfold Deadcodeproof.match_prog Deadcode.transf_fundef
  infer_instance

private instance allocMatchLink [Allocation.RegallocOracle] :
    TransfLink Allocproof.match_prog := by
  unfold Allocproof.match_prog Allocation.transf_fundef
  infer_instance

private instance tunnelingMatchLink : TransfLink Tunnelingproof.match_prog := by
  unfold Tunnelingproof.match_prog Tunneling.tunnel_fundef
  infer_instance

private instance linearizeMatchLink [Linearize.EnumerationOracle] :
    TransfLink Linearizeproof.match_prog := by
  unfold Linearizeproof.match_prog Linearize.transf_fundef
  infer_instance

private instance cleanupLabelsMatchLink :
    TransfLink CleanupLabelsproof.match_prog := by
  unfold CleanupLabelsproof.match_prog CleanupLabels.transf_fundef
  infer_instance

private instance debugvarMatchLink : TransfLink Debugvarproof.match_prog := by
  unfold Debugvarproof.match_prog Debugvar.transf_fundef
  infer_instance

private instance stackingMatchLink : TransfLink Stackingproof.match_prog := by
  unfold Stackingproof.match_prog Stacking.transf_fundef
  infer_instance

private instance asmgenMatchLink : TransfLink Asmgenproof.match_prog := by
  unfold Asmgenproof.match_prog Asmgen.transf_fundef
  infer_instance

/-- The RTL-to-Asm suffix of `Compiler.CompCert's_passes`. -/
def rtl_passes [CompilerOptions] [SelectOp.SymbolRelocationOracle]
    [Inlining.InliningOracle] [Linearize.EnumerationOracle]
    [Allocation.RegallocOracle] :
    Passes (Language_gen RTL.program inferInstance)
      (Language_gen Asm.program inferInstance) :=
  .pass_cons (compilerPass (match_if optim_tailcalls Tailcallproof.match_prog))
  (.pass_cons (compilerPass Inliningproof.match_prog)
  (.pass_cons (compilerPass Renumberproof.match_prog)
  (.pass_cons (compilerPass (match_if optim_constprop Constpropproof.match_prog))
  (.pass_cons (compilerPass (match_if optim_constprop Renumberproof.match_prog))
  (.pass_cons (compilerPass (match_if optim_CSE CSEproof.match_prog))
  (.pass_cons (compilerPass (match_if optim_redundancy Deadcodeproof.match_prog))
  (.pass_cons (compilerPass Unusedglobproof.match_prog)
  (.pass_cons (compilerPass Allocproof.match_prog)
  (.pass_cons (compilerPass Tunnelingproof.match_prog)
  (.pass_cons (compilerPass Linearizeproof.match_prog)
  (.pass_cons (compilerPass CleanupLabelsproof.match_prog)
  (.pass_cons (compilerPass (match_if debug Debugvarproof.match_prog))
  (.pass_cons (compilerPass Stackingproof.match_prog)
  (.pass_cons (compilerPass Asmgenproof.match_prog)
    (.pass_nil (Language_gen Asm.program inferInstance))))))))))))))))

/-- The complete backend suffix, independently checkable while the final
frontend proof modules are integrated. -/
def backend_passes [CompilerOptions] [SelectOp.SymbolRelocationOracle]
    [Selection.IfConversionHeuristic] [RTLgen.BranchPredictionOracle]
    [Inlining.InliningOracle] [Linearize.EnumerationOracle]
    [Allocation.RegallocOracle] :
    Passes (Language_gen Cminor.program inferInstance)
      (Language_gen Asm.program inferInstance) :=
  .pass_cons (compilerPass Selectionproof.match_prog)
    (.pass_cons (compilerPass RTLgenproof.match_prog) rtl_passes)

/-- The stable lowering suffix beginning after local simplification. -/
def lowering_passes [CompilerOptions] [SelectOp.SymbolRelocationOracle]
    [Selection.IfConversionHeuristic] [RTLgen.BranchPredictionOracle]
    [Inlining.InliningOracle] [Linearize.EnumerationOracle]
    [Allocation.RegallocOracle] :
    Passes (Language_gen Clight.program inferInstance)
      (Language_gen Asm.program inferInstance) :=
  .pass_cons (compilerPass Cshmgenproof.match_prog)
    (.pass_cons (compilerPass Cminorgenproof.match_prog) backend_passes)

/-- `Compiler.CompCert's_passes`: the complete relational pass chain from C
    syntax to x86 assembly. -/
def CompCert's_passes [CompilerOptions] [SelectOp.SymbolRelocationOracle]
    [Selection.IfConversionHeuristic] [RTLgen.BranchPredictionOracle]
    [Inlining.InliningOracle] [Linearize.EnumerationOracle]
    [Allocation.RegallocOracle] :
    Passes (Language_gen Csyntax.program inferInstance)
      (Language_gen Asm.program inferInstance) :=
  .pass_cons (compilerPass SimplExprproof.match_prog)
    (.pass_cons (compilerPass SimplLocalsproof.match_prog) lowering_passes)

/-- `Compiler.match_prog`: the relational characterization of successful
    whole-program compilation. -/
def match_prog [CompilerOptions] [SelectOp.SymbolRelocationOracle]
    [Selection.IfConversionHeuristic] [RTLgen.BranchPredictionOracle]
    [Inlining.InliningOracle] [Linearize.EnumerationOracle]
    [Allocation.RegallocOracle] : Csyntax.program → Asm.program → Prop :=
  (@compose_passes (Language_gen Csyntax.program inferInstance)
    (Language_gen Asm.program inferInstance) CompCert's_passes).pass_match

/-- Executable RTL compilation produces the relational backend-pass chain. -/
theorem transf_rtl_program_match [CompilerPrinters] [CompilerOptions]
    [SelectOp.SymbolRelocationOracle] [Inlining.InliningOracle]
    [Linearize.EnumerationOracle] [Allocation.RegallocOracle]
    {prog : RTL.program} {tp : Asm.program}
    (h : transf_rtl_program prog = .ok tp) :
    (@compose_passes (Language_gen RTL.program inferInstance)
      (Language_gen Asm.program inferInstance) rtl_passes).pass_match prog tp := by
  unfold transf_rtl_program at h
  simp [print] at h
  let p₁ := total_if optim_tailcalls Tailcall.transf_program prog
  cases h₂ : Inlining.transf_program p₁ with
  | error msg => simp [p₁, h₂] at h
  | ok p₂ =>
    let p₃ := Renumber.transf_program p₂
    let p₄ := total_if optim_constprop Constprop.transf_program p₃
    let p₅ := total_if optim_constprop Renumber.transf_program p₄
    cases h₆ : partial_if optim_CSE CSE.transf_program p₅ with
    | error msg => simp [p₁, h₂, p₃, p₄, p₅, h₆] at h
    | ok p₆ =>
      cases h₇ : partial_if optim_redundancy Deadcode.transf_program p₆ with
      | error msg => simp [p₁, h₂, p₃, p₄, p₅, h₆, h₇] at h
      | ok p₇ =>
        cases h₈ : Unusedglob.transform_program p₇ with
        | error msg =>
          simp [p₁, h₂, p₃, p₄, p₅, h₆, h₇, h₈] at h
        | ok p₈ =>
          cases h₉ : Allocation.transf_program p₈ with
          | error msg =>
            simp [p₁, h₂, p₃, p₄, p₅, h₆, h₇, h₈, h₉] at h
          | ok p₉ =>
            let p₁₀ := Tunneling.tunnel_program p₉
            cases h₁₁ : Linearize.transf_program p₁₀ with
            | error msg =>
              simp [p₁, h₂, p₃, p₄, p₅, h₆, h₇, h₈, h₉, p₁₀, h₁₁] at h
            | ok p₁₁ =>
              let p₁₂ := CleanupLabels.transf_program p₁₁
              cases h₁₃ : partial_if debug Debugvar.transf_program p₁₂ with
              | error msg =>
                simp [p₁, h₂, p₃, p₄, p₅, h₆, h₇, h₈, h₉, p₁₀,
                  h₁₁, p₁₂, h₁₃] at h
              | ok p₁₃ =>
                cases h₁₄ : Stacking.transf_program p₁₃ with
                | error msg =>
                  simp [p₁, h₂, p₃, p₄, p₅, h₆, h₇, h₈, h₉, p₁₀,
                    h₁₁, p₁₂, h₁₃, h₁₄] at h
                | ok p₁₄ =>
                  simp [p₁, h₂, p₃, p₄, p₅, h₆, h₇, h₈, h₉, p₁₀,
                    h₁₁, p₁₂, h₁₃, h₁₄] at h
                  simp only [rtl_passes, compose_passes, pass_compose,
                    compilerPass]
                  refine ⟨p₁, ?_, p₂, ?_, p₃, ?_, p₄, ?_, p₅, ?_,
                    p₆, ?_, p₇, ?_, p₈, ?_, p₉, ?_, p₁₀, ?_, p₁₁, ?_,
                    p₁₂, ?_, p₁₃, ?_, p₁₄, ?_, tp, ?_, rfl⟩
                  · exact total_if_match optim_tailcalls Tailcall.transf_program
                      Tailcallproof.match_prog prog
                      Tailcallproof.transf_program_match
                  · exact Inliningproof.transf_program_match h₂
                  · exact Renumberproof.transf_program_match p₂
                  · exact total_if_match optim_constprop
                      Constprop.transf_program Constpropproof.match_prog p₃
                      Constpropproof.transf_program_match
                  · exact total_if_match optim_constprop
                      Renumber.transf_program Renumberproof.match_prog p₄
                      Renumberproof.transf_program_match
                  · exact partial_if_match optim_CSE CSE.transf_program
                      CSEproof.match_prog p₅ p₆
                      (fun _ _ ht => CSEproof.transf_program_match ht) h₆
                  · exact partial_if_match optim_redundancy
                      Deadcode.transf_program Deadcodeproof.match_prog p₆ p₇
                      (fun _ _ ht => Deadcodeproof.transf_program_match ht) h₇
                  · exact Unusedglobproof.transf_program_match h₈
                  · exact Allocproof.transf_program_match h₉
                  · exact Tunnelingproof.transf_program_match p₉
                  · exact Linearizeproof.transf_program_match h₁₁
                  · exact CleanupLabelsproof.transf_program_match p₁₁
                  · exact partial_if_match debug Debugvar.transf_program
                      Debugvarproof.match_prog p₁₂ p₁₃
                      (fun _ _ ht => Debugvarproof.transf_program_match ht) h₁₃
                  · exact Stackingproof.transf_program_match h₁₄
                  · exact Asmgenproof.transf_program_match h

/-- Executable Cminor compilation produces the complete relational backend
chain. -/
theorem transf_cminor_program_match [CompilerPrinters] [CompilerOptions]
    [SelectOp.SymbolRelocationOracle] [Selection.IfConversionHeuristic]
    [RTLgen.BranchPredictionOracle] [Inlining.InliningOracle]
    [Linearize.EnumerationOracle] [Allocation.RegallocOracle]
    {prog : Cminor.program} {tp : Asm.program}
    (h : transf_cminor_program prog = .ok tp) :
    (@compose_passes (Language_gen Cminor.program inferInstance)
      (Language_gen Asm.program inferInstance) backend_passes).pass_match
        prog tp := by
  unfold transf_cminor_program at h
  simp [print] at h
  cases h₁ : Selection.sel_program prog with
  | error msg => simp [h₁] at h
  | ok p₁ =>
    cases h₂ : RTLgen.transl_program p₁ with
    | error msg => simp [h₁, h₂] at h
    | ok p₂ =>
      simp [h₁, h₂] at h
      have htail := transf_rtl_program_match h
      simp only [backend_passes, compose_passes, pass_compose, compilerPass]
      exact ⟨p₁, Selectionproof.transf_program_match prog p₁ h₁,
        p₂, RTLgenproof.transf_program_match h₂, htail⟩

/-- `Compiler.transf_c_program_match`: successful executable compilation
    realizes the complete relational pass chain. -/
theorem transf_c_program_match [CompilerPrinters] [CompilerOptions]
    [SimplExpr.FreshIdentOracle] [SelectOp.SymbolRelocationOracle]
    [Selection.IfConversionHeuristic] [RTLgen.BranchPredictionOracle]
    [Inlining.InliningOracle] [Linearize.EnumerationOracle]
    [Allocation.RegallocOracle]
    {prog : Csyntax.program} {tprog : Asm.program}
    (h : transf_c_program prog = .ok tprog) : match_prog prog tprog := by
  unfold transf_c_program at h
  cases h₁ : SimplExpr.transl_program prog with
  | error msg => simp [h₁] at h
  | ok p₁ =>
    simp [h₁] at h
    unfold transf_clight_program at h
    simp [print] at h
    cases h₂ : SimplLocals.transf_program p₁ with
    | error msg => simp [h₂] at h
    | ok p₂ =>
      cases h₃ : Cshmgen.transl_program p₂ with
      | error msg => simp [h₂, h₃] at h
      | ok p₃ =>
        cases h₄ : Cminorgen.transl_program p₃ with
        | error msg => simp [h₂, h₃, h₄] at h
        | ok p₄ =>
          simp [h₂, h₃, h₄] at h
          have htail := transf_cminor_program_match h
          unfold match_prog
          simp only [CompCert's_passes, compose_passes, pass_compose,
            compilerPass]
          exact ⟨p₁, SimplExprproof.transf_program_match h₁,
            p₂, SimplLocalsproof.match_transf_program h₂,
            p₃, Cshmgenproof.transf_program_match h₃,
            p₄, Cminorgenproof.transf_program_match h₄, htail⟩

/-! ## Generic simulation lemmas for optional passes -/

/-- `Compiler.forward_simulation_identity`. -/
theorem forward_simulation_identity (sem : Smallstep.Semantics) :
    Smallstep.ForwardSimulation sem sem := by
  apply Smallstep.forward_simulation_step (fun _ => rfl) Eq
  · intro state hinit
    exact ⟨state, hinit, rfl⟩
  · intro source target result hmatch hfinal
    subst target
    exact hfinal
  · intro source trace source' hstep target hmatch
    subst target
    exact ⟨source', hstep, rfl⟩

/-- `Compiler.match_if_simulation`. -/
theorem match_if_simulation {A : Type} (sem : A → Smallstep.Semantics)
    (flag : Unit → Bool) (transf : A → A → Prop) (prog tprog : A)
    (hmatch : match_if flag transf prog tprog)
    (hsim : ∀ p tp, transf p tp →
      Smallstep.ForwardSimulation (sem p) (sem tp)) :
    Smallstep.ForwardSimulation (sem prog) (sem tprog) := by
  unfold match_if at hmatch
  split at hmatch
  · exact hsim prog tprog hmatch
  · subst tprog
    exact forward_simulation_identity (sem prog)

/-- Bridge the source-local constructive strategy receptiveness record to the
    shared Smallstep interface used by atomic factorization. -/
private theorem strategyStronglyReceptive [ExternalCalls]
    (p : Csyntax.program) [Cstrategy.StrategyDecisions (Csem.globalenv p)] :
    Smallstep.StronglyReceptive (Cstrategy.semantics p) := by
  rcases Cstrategy.semantics_strongly_receptive p with ⟨hreceptive, htraces⟩
  constructor
  · exact hreceptive
  · intro s t s' hstep
    exact htraces s t s' hstep

private theorem sourceBackwardOfStrategyForward [ExternalCalls]
    (p : Csyntax.program) (tp : Asm.program)
    [Cstrategy.StrategyDecisions (Csem.globalenv p)]
    (hforward : Smallstep.ForwardSimulation (Cstrategy.semantics p)
      (Asm.semantics tp)) :
    Smallstep.BackwardSimulation (Csem.semantics p) (Asm.semantics tp) := by
  have hdet := Asm.semantics_determinate tp
  have hstrong := strategyStronglyReceptive p
  have hatomicForward : Smallstep.ForwardSimulation
      (Smallstep.atomic (Cstrategy.semantics p)) (Asm.semantics tp) :=
    Smallstep.factor_forward_simulation hforward hdet.sd_traces
  have hatomicBackward : Smallstep.BackwardSimulation
      (Smallstep.atomic (Cstrategy.semantics p)) (Asm.semantics tp) :=
    Smallstep.forward_to_backward_simulation _ _ hatomicForward
      (Smallstep.atomic_receptive hstrong) hdet
  have hstrategyBackward : Smallstep.BackwardSimulation
      (Csem.semantics p) (Smallstep.atomic (Cstrategy.semantics p)) :=
    Smallstep.factor_backward_simulation (Cstrategy.strategy_simulation p)
      (Csem.semantics_single_events p) hstrong.ssr_well_behaved
  exact Smallstep.compose_backward_simulation hdet.sd_traces
    hstrategyBackward hatomicBackward

/-- The relational RTL-to-Asm suffix preserves semantics.  This is the
backend portion of `Compiler.cstrategy_semantic_preservation`. -/
theorem rtl_semantic_preservation [ExternalCalls] [CompilerOptions]
    [SelectOp.SymbolRelocationOracle] [Inlining.InliningOracle]
    [Linearize.EnumerationOracle] [Allocation.RegallocOracle]
    {prog : RTL.program} {tprog : Asm.program}
    (hmatch :
      (@compose_passes (Language_gen RTL.program inferInstance)
        (Language_gen Asm.program inferInstance) rtl_passes).pass_match
          prog tprog) :
    Smallstep.ForwardSimulation (RTL.semantics prog) (Asm.semantics tprog) := by
  simp only [rtl_passes, compose_passes, pass_compose, compilerPass] at hmatch
  rcases hmatch with
    ⟨p₁, h₁, p₂, h₂, p₃, h₃, p₄, h₄, p₅, h₅, p₆, h₆,
      p₇, h₇, p₈, h₈, p₉, h₉, p₁₀, h₁₀, p₁₁, h₁₁,
      p₁₂, h₁₂, p₁₃, h₁₃, p₁₄, h₁₄, p₁₅, h₁₅, rfl⟩
  apply Smallstep.compose_forward_simulations
    (match_if_simulation RTL.semantics optim_tailcalls
      Tailcallproof.match_prog prog p₁ h₁
      (fun p tp h => Tailcallproof.transf_program_correct p tp h))
  apply Smallstep.compose_forward_simulations
    (Inliningproof.transf_program_correct p₁ p₂ h₂)
  apply Smallstep.compose_forward_simulations
    (Renumberproof.transf_program_correct p₂ p₃ h₃)
  apply Smallstep.compose_forward_simulations
    (match_if_simulation RTL.semantics optim_constprop
      Constpropproof.match_prog p₃ p₄ h₄
      (fun p tp h => Constpropproof.transf_program_correct p tp h))
  apply Smallstep.compose_forward_simulations
    (match_if_simulation RTL.semantics optim_constprop
      Renumberproof.match_prog p₄ p₅ h₅
      (fun p tp h => Renumberproof.transf_program_correct p tp h))
  apply Smallstep.compose_forward_simulations
    (match_if_simulation RTL.semantics optim_CSE CSEproof.match_prog
      p₅ p₆ h₆ (fun p tp h => CSEproof.transf_program_correct p tp h))
  apply Smallstep.compose_forward_simulations
    (match_if_simulation RTL.semantics optim_redundancy
      Deadcodeproof.match_prog p₆ p₇ h₇
      (fun p tp h => Deadcodeproof.transf_program_correct p tp h))
  apply Smallstep.compose_forward_simulations
    (Unusedglobproof.transf_program_correct h₈)
  apply Smallstep.compose_forward_simulations
    (Allocproof.transf_program_correct p₈ p₉ h₉)
  apply Smallstep.compose_forward_simulations
    (Tunnelingproof.transf_program_correct p₉ p₁₀ h₁₀)
  apply Smallstep.compose_forward_simulations
    (Linearizeproof.transf_program_correct p₁₀ p₁₁ h₁₁)
  apply Smallstep.compose_forward_simulations
    (CleanupLabelsproof.transf_program_correct p₁₁ p₁₂ h₁₂)
  apply Smallstep.compose_forward_simulations
    (match_if_simulation Linear.semantics debug Debugvarproof.match_prog
      p₁₂ p₁₃ h₁₃
      (fun p tp h => Debugvarproof.transf_program_correct p tp h))
  apply Smallstep.compose_forward_simulations
    (Stackingproof.transf_program_correct p₁₃ p₁₄ h₁₄
      Asmgenproof.return_address_offset
      (fun _ _ _ _ h => Asmgenproof.return_address_exists h))
  exact Asmgenproof.transf_program_correct p₁₄ p₁₅ h₁₅

/-- The complete Cminor-to-Asm backend preserves semantics. -/
theorem backend_semantic_preservation [ExternalCalls] [CompilerOptions]
    [SelectOp.SymbolRelocationOracle] [Selection.IfConversionHeuristic]
    [RTLgen.BranchPredictionOracle] [Inlining.InliningOracle]
    [Linearize.EnumerationOracle] [Allocation.RegallocOracle]
    {prog : Cminor.program} {tprog : Asm.program}
    (hmatch :
      (@compose_passes (Language_gen Cminor.program inferInstance)
        (Language_gen Asm.program inferInstance) backend_passes).pass_match
          prog tprog) :
    Smallstep.ForwardSimulation (Cminor.semantics prog)
      (Asm.semantics tprog) := by
  simp only [backend_passes, compose_passes, pass_compose, compilerPass]
    at hmatch
  rcases hmatch with ⟨p₁, h₁, p₂, h₂, htail⟩
  apply Smallstep.compose_forward_simulations
    (Selectionproof.transf_program_correct prog p₁ h₁)
  apply Smallstep.compose_forward_simulations
    (RTLgenproof.transf_program_correct p₁ p₂ h₂)
  exact rtl_semantic_preservation htail

/-- The stable Clight-to-Asm lowering suffix preserves semantics. -/
theorem lowering_semantic_preservation [ExternalCalls] [CompilerOptions]
    [SelectOp.SymbolRelocationOracle] [Selection.IfConversionHeuristic]
    [RTLgen.BranchPredictionOracle] [Inlining.InliningOracle]
    [Linearize.EnumerationOracle] [Allocation.RegallocOracle]
    {prog : Clight.program} {tprog : Asm.program}
    (hmatch :
      (@compose_passes (Language_gen Clight.program inferInstance)
        (Language_gen Asm.program inferInstance) lowering_passes).pass_match
          prog tprog) :
    Smallstep.ForwardSimulation (Clight.semantics2 prog)
      (Asm.semantics tprog) := by
  simp only [lowering_passes, compose_passes, pass_compose, compilerPass]
    at hmatch
  rcases hmatch with ⟨p₁, h₁, p₂, h₂, htail⟩
  apply Smallstep.compose_forward_simulations
    (Cshmgenproof.transl_program_correct prog p₁ h₁)
  apply Smallstep.compose_forward_simulations
    (Cminorgenproof.transl_program_correct p₁ p₂ h₂)
  exact backend_semantic_preservation htail

/-- `Compiler.cstrategy_semantic_preservation`: the complete relational
    compiler chain gives both the forward strategy simulation and its atomic
    backward form. -/
theorem cstrategy_semantic_preservation [ExternalCalls] [CompilerOptions]
    [SelectOp.SymbolRelocationOracle] [Selection.IfConversionHeuristic]
    [RTLgen.BranchPredictionOracle] [Inlining.InliningOracle]
    [Linearize.EnumerationOracle] [Allocation.RegallocOracle]
    (p : Csyntax.program) (tp : Asm.program)
    [Cstrategy.StrategyDecisions (Csem.globalenv p)]
    (hmatch : match_prog p tp) :
    Smallstep.ForwardSimulation (Cstrategy.semantics p) (Asm.semantics tp) ∧
      Smallstep.BackwardSimulation
        (Smallstep.atomic (Cstrategy.semantics p)) (Asm.semantics tp) := by
  unfold match_prog at hmatch
  simp only [CompCert's_passes, compose_passes, pass_compose, compilerPass]
    at hmatch
  rcases hmatch with ⟨p₁, h₁, p₂, h₂, htail⟩
  have hforward : Smallstep.ForwardSimulation
      (Cstrategy.semantics p) (Asm.semantics tp) := by
    apply Smallstep.compose_forward_simulations
      (SimplExprproof.transl_program_correct p p₁ h₁)
    apply Smallstep.compose_forward_simulations
      (SimplLocalsproof.transf_program_correct p₁ p₂ h₂)
    exact lowering_semantic_preservation htail
  refine ⟨hforward, ?_⟩
  have hdet := Asm.semantics_determinate tp
  exact Smallstep.forward_to_backward_simulation _ _
    (Smallstep.factor_forward_simulation hforward hdet.sd_traces)
    (Smallstep.atomic_receptive (strategyStronglyReceptive p)) hdet

/-- `Compiler.c_semantic_preservation`: the source C semantics is backward
    simulated by the generated assembly semantics. -/
theorem c_semantic_preservation [ExternalCalls] [CompilerOptions]
    [SelectOp.SymbolRelocationOracle] [Selection.IfConversionHeuristic]
    [RTLgen.BranchPredictionOracle] [Inlining.InliningOracle]
    [Linearize.EnumerationOracle] [Allocation.RegallocOracle]
    (p : Csyntax.program) (tp : Asm.program)
    [Cstrategy.StrategyDecisions (Csem.globalenv p)]
    (hmatch : match_prog p tp) :
    Smallstep.BackwardSimulation (Csem.semantics p) (Asm.semantics tp) := by
  exact sourceBackwardOfStrategyForward p tp
    (cstrategy_semantic_preservation p tp hmatch).1

/-- `Compiler.transf_c_program_correct`: successful monolithic compilation
    preserves the source C semantics. -/
theorem transf_c_program_correct [ExternalCalls] [CompilerPrinters]
    [CompilerOptions] [SimplExpr.FreshIdentOracle]
    [SelectOp.SymbolRelocationOracle] [Selection.IfConversionHeuristic]
    [RTLgen.BranchPredictionOracle] [Inlining.InliningOracle]
    [Linearize.EnumerationOracle] [Allocation.RegallocOracle]
    (p : Csyntax.program) (tp : Asm.program)
    [Cstrategy.StrategyDecisions (Csem.globalenv p)]
    (htrans : transf_c_program p = .ok tp) :
    Smallstep.BackwardSimulation (Csem.semantics p) (Asm.semantics tp) :=
  c_semantic_preservation p tp (transf_c_program_match htrans)

/-- `Compiler.separate_transf_c_program_correct`: separately compiled units
    can be linked to assembly whose semantics backward-simulates the linked C
    program. -/
theorem separate_transf_c_program_correct [ExternalCalls] [CompilerPrinters]
    [CompilerOptions] [SimplExpr.FreshIdentOracle]
    [SelectOp.SymbolRelocationOracle] [Selection.IfConversionHeuristic]
    [RTLgen.BranchPredictionOracle] [Inlining.InliningOracle]
    [Linearize.EnumerationOracle] [Allocation.RegallocOracle]
    (c_units : NList Csyntax.program) (asm_units : NList Asm.program)
    (c_program : Csyntax.program)
    [Cstrategy.StrategyDecisions (Csem.globalenv c_program)]
    (hunits : NListForall2
      (fun cu acu => transf_c_program cu = .ok acu) c_units asm_units)
    (hlink : link_list c_units = some c_program) :
    ∃ asm_program,
      link_list asm_units = some asm_program ∧
      Smallstep.BackwardSimulation (Csem.semantics c_program)
        (Asm.semantics asm_program) := by
  have hmatches : NListForall2 match_prog c_units asm_units :=
    hunits.imply (fun cu acu _ _ htrans => transf_c_program_match htrans)
  obtain ⟨asm_program, hasmLink, hmatch⟩ :=
    link_list_compose_passes CompCert's_passes hmatches hlink
  exact ⟨asm_program, hasmLink,
    c_semantic_preservation c_program asm_program hmatch⟩

end Compiler
end LCC
