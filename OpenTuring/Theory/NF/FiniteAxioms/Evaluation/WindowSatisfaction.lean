module
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CoreNumericClauses
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.LocalCantorianSatisfaction
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.MixedClauseSatisfaction

/-! Satisfaction of all forty literal clauses in one actual bounded
truth set. The three geometric premises are consumed by the proved local,
coherent-witness, and mixed-graph evaluations. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Supported
open OpenTuring.OmegaInterpretation (arithmeticTranslation)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} {ladder : ClosedLadder order} {top : Ordinal V}
variable {placement truthSet : V} {base cutoff : arithmeticTranslation.Model V}

theorem Window.satisfied (window : Window top placement base)
    (common : WindowTruth (SupportedAlgebra.algebra ladder top) (SupportedAlgebra.membership ladder top)
      placement cutoff base (position base 5) (FiniteSatisfaction.truthPredicate truthSet))
    (supported : BoundedFlagsHaveSupport ladder top placement base cutoff)
    (indices : NamedIndicesAgree ladder top placement base cutoff) :
    FiniteSatisfaction.Satisfied truthSet cutoff.val := by
  intro clause
  cases clause with
  | inl clause => exact window.core_satisfied common clause
  | inr clause =>
    by_cases first : clause = .c1
    · exact window.mixed_satisfied common supported indices clause (.inl first)
    by_cases second : clause = .c2
    · exact window.mixed_satisfied common supported indices clause (.inr (.inl second))
    by_cases third : clause = .c3
    · exact window.mixed_satisfied common supported indices clause (.inr (.inr third))
    exact window.local_cantorian_satisfied common clause ⟨first,second,third⟩

end OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow
