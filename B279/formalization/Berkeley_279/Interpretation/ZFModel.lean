module
public import Berkeley_279.Interpretation.GateHulls
public import OpenTuring.Calculus.CGB2.Semantics.GateHullEquivalence
public import OpenTuring.Calculus.CGB2.Semantics.ZF
@[expose] public section

namespace Berkeley_279.Interpretation
open OpenTuring.Calculus.CGB2.Semantics
open Source OpenTuring.GateModel FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
variable {V : Type} [SetStructure V] [Nonempty V]
local notation "E" => (fun x y : V => x ∈ y)

theorem literalValid_of_ZF [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (graph : OpenTuring.SetTheory.Graph.GraphSentenceMeaning E) : LiteralValid E := by
  intro p hp s
  rcases hp with rfl | rfl | rfl | rfl
  · apply (SetTheory.eval_axiom1 E (fun x y => x ≠ y) s).mpr
    exact fun same neq => neq (mem_ext_iff.mpr same)
  · apply (SetTheory.eval_axiom2 E (fun x y => x ≠ y) s).mpr
    intro member
    have : IsNonempty (s 0) := ⟨s 1, member⟩
    obtain ⟨x, hx, minimal⟩ := FFL.FirstOrder.SetTheory.foundation (s 0)
    exact ⟨x, hx, fun z hz hzA => minimal z hzA hz⟩
  · exact (SetTheory.eval_axiom3 E (fun x y => x ≠ y) s).mpr
      ⟨s 0 ∩ s 2, fun _ => mem_inter_iff⟩
  · exact (SetTheory.eval_axiom4 E (fun x y => x ≠ y) s).mpr graph

theorem model_of_ZF_with_graph [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (graph : OpenTuring.SetTheory.Graph.GraphSentenceMeaning E) : Model E :=
  ⟨gateValid_of_ZF, literalValid_of_ZF graph⟩

/-- Exact model calibration on the original membership relation. This is
an equivalence of model properties, not a syntactic completeness theorem. -/
theorem model_iff_ZF_with_graph :
    Model E ↔ (V↓[ℒₛₑₜ] ⊧* 𝗭𝗙) ∧ OpenTuring.SetTheory.Graph.GraphSentenceMeaning E := by
  refine ⟨canonical_model_is_ZF_with_graph, fun ⟨zf, graph⟩ => ?_⟩
  have := zf
  exact model_of_ZF_with_graph graph

theorem consistent_of_ZF_with_graph [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (graph : OpenTuring.SetTheory.Graph.GraphSentenceMeaning E) : OpenTuring.Calculus.CGB2.BeforeAX.Consistent Source.extraAxioms :=
  consistent_of_model (model_of_ZF_with_graph graph)

end Berkeley_279.Interpretation
