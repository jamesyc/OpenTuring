module
public import OpenTuring.Theory.NF.FiniteAxioms.Models
public import OpenTuring.Theory.NF.FiniteAxioms.CoreCompleteness

/-! External derivation preservation into the concrete finite presentations.
The target witnesses are actual derivations in the library's first-order LK
calculus. Completeness is used at this external boundary. These theorems do not
assert a primitive recursive compiler or its correctness for nonstandard proof
codes in arbitrary arithmetic models. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms
open FFL FFL.FirstOrder

theorem derives_translate (p : OpenTuring.Logic.Membership.Sentence)
    (proved : withCS.Derives p.formula) : theory ⊢ translate p :=
  Theory.Proof.small_complete (translate_consequence_of_derives p proved)

theorem refutation_of_refutation
    (refutation : withCS.Derives .bot) : theory ⊢ (⊥ : Sentence language) :=
  derives_translate ⟨.bot,trivial⟩ refutation

theorem consistent_of_finite_consistent
    (consistent : Entailment.Consistent theory) :
    OpenTuring.Logic.Membership.Theory.Consistent withCS := by
  intro refutation
  exact (Entailment.consistent_iff_unprovable_bot.mp consistent)
    (refutation_of_refutation refutation)

end OpenTuring.Theory.NF.FiniteAxioms
