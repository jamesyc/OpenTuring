module
public import OpenTuring.SetTheory.Coding.SetSatisfaction

/-! The bounded existential equation of the existing internal evaluator. -/
@[expose] public section
namespace OpenTuring.SetTheory.Coding.FormulaWords
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.OmegaInterpretation
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

theorem Satisfies.boundedExistential {d word i args : V} (well : IsFormulaWord word)
    (inside : i ∈ lh word) (params : Tuple d args (nodeArity word i)) (tag : nodeKind word i = 5) :
    Satisfies d word i args ↔ ∃value ∈ d, value ∈ znth args (secondOperand word i) ∧
      Satisfies d word (firstOperand word i) (args ⁀' value) := by
  obtain ⟨table,meaning⟩ := evaluation_exists d well
  rw [Satisfies.iff_mem well meaning,meaning.on_tuple well inside params,NodeSatisfies.boundedExistential tag]
  simp only [Satisfies.iff_mem well meaning]

end OpenTuring.SetTheory.Coding.FormulaWords
