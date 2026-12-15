module
import OTAxiomCheck
import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.WindowSatisfaction

set_option warningAsError true
assert_not_imported OpenTuring.Theory.NFU.Syntax OpenTuring.RegisterMachine.Basic

run_cmd OTAxiomCheck.check .exact OTAxiomCheck.standard [
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow.Window.core_satisfied,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow.Window.local_cantorian_satisfied,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow.Window.c1_meaning,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow.Window.c2_meaning,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow.Window.c3_meaning,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow.Window.mixed_satisfied,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow.Window.satisfied]

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Supported
open OpenTuring.OmegaInterpretation (arithmeticTranslation)
open OpenTuring.Theory.NF.FiniteAxioms
open OpenTuring.Theory.NF.FiniteAxioms.Evaluation
open OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The same actual bounded truth set satisfies the pure core, local
Cantorian, and mixed graph clauses, for every internal assignment. -/
example {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)
    {placement truthSet : V} {base cutoff : arithmeticTranslation.Model V}
    (window : Window top placement base)
    (common : WindowTruth (SupportedAlgebra.algebra ladder top) (SupportedAlgebra.membership ladder top)
      placement cutoff base (position base 5) (FiniteSatisfaction.truthPredicate truthSet))
    (supported : BoundedFlagsHaveSupport ladder top placement base cutoff)
    (indices : NamedIndicesAgree ladder top placement base cutoff) :
    FiniteSatisfaction.Satisfied truthSet cutoff.val :=
  window.satisfied common supported indices
