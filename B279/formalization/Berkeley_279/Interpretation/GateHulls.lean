module
public import Berkeley_279.Interpretation.CanonicalModel
public import OpenTuring.Calculus.CGB2.Semantics.GateHullEquivalence
@[expose] public section

namespace Berkeley_279.Interpretation
open OpenTuring.Calculus.CGB2.Semantics
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

/-- Every inhabited canonical model of the actual gate and literal
matrices satisfies full Foundation ZF on its original membership relation.
This eliminates the separate GateHull premise of `model_is_ZF`.
It does not assert model existence from syntactic consistency. -/
theorem canonical_model_is_ZF {V : Type} [SetStructure V] [Nonempty V]
    (model : Model (fun x y : V => x ∈ y)) : V↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := by
  let : OpenTuring.GateModel.GateHull V := gateHull_of_gateValid model.gate
  exact model_is_ZF model

/-- The finite native theory interprets ZF plus the exact source graph
sentence without changing the membership structure or adding object Choice.
The later graph-to-Berkeley theorem is not part of this statement. -/
theorem canonical_model_is_ZF_with_graph {V : Type} [SetStructure V] [Nonempty V]
    (model : Model (fun x y : V => x ∈ y)) :
    (V↓[ℒₛₑₜ] ⊧* 𝗭𝗙) ∧ OpenTuring.SetTheory.Graph.GraphSentenceMeaning (fun x y : V => x ∈ y) :=
  ⟨canonical_model_is_ZF model, model_has_graphSentence model⟩

end Berkeley_279.Interpretation
