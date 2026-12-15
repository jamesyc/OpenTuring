module
import OTAxiomCheck
import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CoreNumericClauses
import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.LocalCantorianSatisfaction

set_option warningAsError true
assert_not_imported OpenTuring.Theory.NFU.Syntax OpenTuring.RegisterMachine.Basic

run_cmd OTAxiomCheck.check .exact OTAxiomCheck.standard [
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CoreTypedClauses.meaning_holds,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow.Window.eval_pair,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow.Window.eval_singletonImage,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow.Window.core_meaning_iff,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow.Window.core_satisfied,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow.Window.u1a_meaning,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow.Window.u1b_meaning,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow.Window.u2_meaning,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow.Window.witness_edge,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow.Window.witness_equal,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow.Window.k1a_meaning,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow.Window.k1b_meaning,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow.Window.k2a_meaning,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow.Window.k2b_meaning,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow.Window.k3a_meaning,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow.Window.k3c_meaning,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow.Window.k3s_meaning,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow.Window.k3t_meaning,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow.Window.k3p_meaning,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow.Window.k3q_meaning,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow.Window.k3o_meaning,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow.Window.k3n_meaning,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow.Window.local_cantorian_satisfied]

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Supported
open OpenTuring.OmegaInterpretation (arithmeticTranslation)
open OpenTuring.Theory.NF.FiniteAxioms
open OpenTuring.Theory.NF.FiniteAxioms.Evaluation
open OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A triple-projection clause and a coherent-failure clause both use the
actual bounded truth predicate, including arbitrary internal assignments. -/
example {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)
    {placement truthSet : V} {base cutoff : arithmeticTranslation.Model V}
    (window : Window top placement base)
    (common : WindowTruth (SupportedAlgebra.algebra ladder top) (SupportedAlgebra.membership ladder top)
      placement cutoff base (position base 5) (FiniteSatisfaction.truthPredicate truthSet)) :
    FiniteSatisfaction.ClauseSatisfied (.inl .m7) truthSet cutoff.val ∧
      FiniteSatisfaction.ClauseSatisfied (.inr .k3n) truthSet cutoff.val :=
  ⟨window.core_satisfied common .m7,window.local_cantorian_satisfied common .k3n (by decide)⟩
