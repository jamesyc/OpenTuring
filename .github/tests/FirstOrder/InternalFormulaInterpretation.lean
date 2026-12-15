module
import OTAxiomCheck
import OpenTuring.FirstOrder.InternalFormulaInterpretation

set_option warningAsError true
assert_not_imported OpenTuring.Theory.NF.Axioms OpenTuring.Theory.NFU.Syntax
  OpenTuring.Theory.ZF.Axioms OpenTuring.Calculus.Applicative.FirstOrder.Syntax
  OpenTuring.RegisterMachine.Basic OpenTuring.FirstOrder.InternalPropositional.Formulas

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.FirstOrder.InternalFormulaInterpretation

example {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    {S T : Language} [S.Encodable] [S.LORDefinable] [T.Encodable] [T.LORDefinable]
    [OpenTuring.FirstOrder.RelationalLanguage S V] (templates : Templates S T V)
    (source : Theory S) [source.Δ₁] (target : Theory T) [target.Δ₁]
    (axioms : ∀ p : V, p ∈ source.Δ₁Class → Provable target (templates.formula p))
    (proof : Provable source (^⊥ : V)) : Provable target (^⊥ : V) :=
  templates.refutation axioms proof

example {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    {S T : Language} [S.Encodable] [S.LORDefinable] [T.Encodable] [T.LORDefinable]
    [OpenTuring.FirstOrder.RelationalLanguage S V] (templates : Templates S T V)
    (interpretation : OpenTuring.FirstOrder.FormulaInterpretation S T)
    (quoted : templates.Quotes interpretation) {n : Nat} (formula : Semisentence S n) :
    templates.formula (⌜formula⌝ : V) = ⌜interpretation.translate formula⌝ :=
  templates.formula_quote_closed interpretation quoted formula

run_cmd OTAxiomCheck.check .exact OTAxiomCheck.standard [
  `OpenTuring.FirstOrder.InternalFormulaInterpretation.Templates.atom_defined,
  `OpenTuring.FirstOrder.InternalFormulaInterpretation.Templates.formula_defined,
  `OpenTuring.FirstOrder.InternalFormulaInterpretation.Templates.formula_formed,
  `OpenTuring.FirstOrder.InternalFormulaInterpretation.Templates.formula_neg,
  `OpenTuring.FirstOrder.InternalFormulaInterpretation.Templates.formula_shift,
  `OpenTuring.FirstOrder.InternalFormulaInterpretation.Templates.formula_subst,
  `OpenTuring.FirstOrder.InternalFormulaInterpretation.Templates.formula_free,
  `OpenTuring.FirstOrder.InternalFormulaInterpretation.Templates.derivation,
  `OpenTuring.FirstOrder.InternalFormulaInterpretation.Templates.refutation,
  `OpenTuring.FirstOrder.InternalFormulaInterpretation.Templates.formula_quote_closed]
