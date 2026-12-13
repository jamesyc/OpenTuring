module
public import Berkeley_279.Interpretation.NamedModels
public import Berkeley_279.Interpretation.GraphTheory
public import OpenTuring.Calculus.CGB2.Named.Completeness
@[expose] public section

namespace Berkeley_279.Interpretation
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

/-- Consistency of the actual numerical calculus with the four emitted
axioms supplies a canonical model on an inhabited membership structure. -/
theorem model_of_consistency (consistent : OpenTuring.Calculus.CGB2.BeforeAX.Consistent Source.extraAxioms) :
    ∃ (V : Type) (mem : V → V → Prop), Nonempty V ∧ Model mem := by
  obtain ⟨V, mem, ⟨listing⟩, model⟩ := OpenTuring.Calculus.CGB2.Named.Debruijn.countable_named_model
    (NamedTheory.consistent_of_native_consistent consistent)
  let : Nonempty V := ⟨listing.get 0⟩
  let : SetStructure V := ⟨fun y x => mem x y⟩
  exact ⟨V, mem, inferInstance, NamedTheory.Model.native model⟩

/-- Proof-theoretic calibration of the exact native extension. Both
directions concern syntactic consistency of independently defined calculi. -/
theorem consistent_iff_graph :
    OpenTuring.Calculus.CGB2.BeforeAX.Consistent Source.extraAxioms ↔ GraphTheory.Consistent := by
  refine ⟨fun consistent => ?_, GraphTheory.native_consistent_of_consistent⟩
  obtain ⟨V, mem, inhabited, model⟩ := model_of_consistency consistent
  let := inhabited
  let : SetStructure V := ⟨fun y x => mem x y⟩
  exact GraphTheory.consistent_of_model model

end Berkeley_279.Interpretation
