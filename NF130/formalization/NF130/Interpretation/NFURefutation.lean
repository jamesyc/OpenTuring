module
public import NF130.Interpretation.NFUModel
public import OpenTuring.Theory.NFU.Foundation.Theory
public import OpenTuring.Theory.NFU.Foundation.Infinity
public import Foundation.FirstOrder.LK.Soundness

/-! Standard external proof codes only. The source theory of this implication
is NFU + adjunction Infinity, not NF and not NFU + Infinity + CS. -/
@[expose] public section

namespace NF130.Interpretation
open FFL FFL.FirstOrder
open OpenTuring.Theory.NFU.Foundation

theorem nfu_infinity_consistent_of_not_generated (no : ¬ Calculus.Generated 2) :
    Entailment.Consistent (withInfinity theory) := by
  obtain ⟨V,S,mem,hV,model,inf⟩ := nfu_infinity_of_not_generated no
  let := structureOf S mem
  have : V↓[language] ⊧* withInfinity theory :=
    (models_withInfinity_iff theory).mpr ⟨models_theory_iff.mpr model,inf⟩
  exact FFL.FirstOrder.consistent_of_model (withInfinity theory) V

theorem generated_of_nfu_infinity_refutation
    (h : withInfinity theory ⊢ (⊥ : Sentence language)) : Calculus.Generated 2 := by
  by_contra no
  exact Entailment.consistent_iff_unprovable_bot.mp
    (nfu_infinity_consistent_of_not_generated no) h

end NF130.Interpretation
