module
public import Berkeley_279.Interpretation.NamedModels
public import Berkeley_279.Theory.GraphEquivalence
@[expose] public section

namespace Berkeley_279.NamedTheory
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

/-- The named calculus and the intended Berkeley theory use the same
membership structure; the previously proved graph equivalence supplies
the large-cardinal axiom. -/
theorem Model.berkeley {V : Type} [SetStructure V] [Nonempty V]
    (model : Model (fun x y : V => x ∈ y)) :
    Theory.Model (fun x y : V => x ∈ y) := by
  let : V↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := Interpretation.canonical_model_is_ZF model.native
  intro p hp env
  rcases hp with hZF | rfl
  · exact OpenTuring.SetTheory.Representation.NDSemantics.all_source_zf_axioms_valid V p hZF env
  · exact (OpenTuring.Theory.Berkeley.graphSentence_iff_berkeleyAxiom env).mp
      (Interpretation.model_has_graphSentence model.native)

end Berkeley_279.NamedTheory
