module
public import OpenTuring.Theory.NFU.FiniteEvaluationSatisfaction
public import OpenTuring.Theory.NFU.Foundation.FiniteBankSemantics

/-! The source finite-bank theorem, with its geometric construction
discharged. Completeness is applied to actual equality models of the
displayed NFU theory; no bank sentence is added as an axiom. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.Foundation.FiniteBank
open FFL FFL.FirstOrder

theorem proves_bank : withInfinityCS ⊢ FiniteSatisfaction.bankSentence := by
  apply Theory.Proof.complete_on_eq_models.{0,0}
  intro V inhabited ambient equality axioms
  obtain ⟨model,infinity,cs⟩ := models_withInfinityCS_iff.mp axioms
  exact FiniteSatisfaction.bank_valid_of_satisfaction model cs infinity
    (model.fixed_finite_satisfaction cs infinity)

end OpenTuring.Theory.NFU.Foundation.FiniteBank
