module
public import OpenTuring.Theory.NF.FiniteAxioms.CoreConsequences
public import Foundation.FirstOrder.LK.Completeness.CounterModel

/-! Pure NF to the twenty-two-clause presentation via external LK completeness.
Unlike the direct constructions in CoreDerivations, these results do not
provide a compiler on internal proof codes. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms
open FFL FFL.FirstOrder

theorem derives_translate_nf (p : OpenTuring.Logic.Membership.Sentence)
    (proved : OpenTuring.Theory.NF.Axiom.Derives p.formula) :
    coreTheory ⊢ translate p :=
  Theory.Proof.small_complete (translate_consequence_of_nf_derives p proved)

theorem nf_refutation_of_refutation
    (refutation : OpenTuring.Theory.NF.Axiom.Derives .bot) :
    coreTheory ⊢ (⊥ : Sentence language) :=
  derives_translate_nf ⟨.bot,trivial⟩ refutation

theorem nf_consistent_of_finite_consistent
    (consistent : Entailment.Consistent coreTheory) : OpenTuring.Theory.NF.Consistent := by
  intro refutation
  exact (Entailment.consistent_iff_unprovable_bot.mp consistent)
    (nf_refutation_of_refutation refutation)

end OpenTuring.Theory.NF.FiniteAxioms
