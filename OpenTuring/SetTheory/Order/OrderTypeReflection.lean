module
public import OpenTuring.SetTheory.Order.OrderType

/-! An internally represented ordinal ranking turns a linear relation into
an internal wellorder. Images of internal subsets are collected by the
existing Replacement schema; external well-foundedness is unnecessary. -/
@[expose] public section
namespace OpenTuring.SquareRepresentation.SquareContext
open OpenTuring.Calculus.RelationEquations
open OpenTuring.SetTheory.Membership
open OpenTuring.SetTheory.Arithmetic
variable {A : Type u} {V : Type v} {M : Algebra A} (N : SquareContext M V)

theorem OrderTypeWitness.wellOrder {r : V → V → Prop} {domain height graph : V}
    (witness : N.OrderTypeWitness r domain height graph)
    (comparison : ∀x y, N.mem x domain → N.mem y domain → r x y ∨ x = y ∨ r y x) :
    WellOrderOn N.mem r domain := by
  have valueOrdinal {x y : V} (value : At N.mem graph x y) :=
    witness.ordinal.of_mem ((witness.onto y).mpr ⟨x,value⟩)
  have unique (x y z : V) (first : At N.mem graph x y) (second : At N.mem graph x z) : y = z := by
    obtain ⟨_,_,one⟩ := witness.functionOn.1 x (SetRecursion.at_domain witness.functionOn first)
    exact (one y first).trans (one z second).symm
  refine ⟨?_,?_,comparison,?_⟩
  · intro x member loop
    obtain ⟨y,value,_⟩ := witness.functionOn.1 x member
    exact (valueOrdinal value).not_mem_self ((witness.order x x y y value value).mp loop)
  · intro x y z xIn yIn zIn before after
    obtain ⟨a,xValue,_⟩ := witness.functionOn.1 x xIn
    obtain ⟨b,yValue,_⟩ := witness.functionOn.1 y yIn
    obtain ⟨c,zValue,_⟩ := witness.functionOn.1 z zIn
    exact (witness.order x z a c xValue zValue).mpr
      ((valueOrdinal zValue).transitive b ((witness.order y z b c yValue zValue).mp after)
        a ((witness.order x y a b xValue yValue).mp before))
  · intro subset included populated
    obtain ⟨images,reading⟩ := N.image [graph]
      (Definable.graphValue (N := N) (n := 3) (i := 2) (j := 0) (k := 1)
        (by decide) (by decide) (by decide)) unique subset
    have imagesIncluded : Subset N.mem images height := by
      intro y member
      obtain ⟨x,_,value⟩ := (reading y).mp member
      exact (witness.onto y).mpr ⟨x,value⟩
    obtain ⟨x,xIn⟩ := populated
    obtain ⟨a,xValue,_⟩ := witness.functionOn.1 x (included x xIn)
    obtain ⟨least,inImages,minimal⟩ := witness.ordinal.ordered.least images imagesIncluded
      ⟨a,(reading a).mpr ⟨x,xIn,xValue⟩⟩
    obtain ⟨chosen,inSubset,chosenValue⟩ := (reading least).mp inImages
    refine ⟨chosen,inSubset,?_⟩
    intro y yIn
    obtain ⟨b,yValue,_⟩ := witness.functionOn.1 y (included y yIn)
    rcases minimal b ((reading b).mpr ⟨y,yIn,yValue⟩) with same | before
    · subst b
      rcases comparison chosen y (included chosen inSubset) (included y yIn) with first | equal | second
      · exact ((valueOrdinal chosenValue).not_mem_self
          ((witness.order chosen y least least chosenValue yValue).mp first)).elim
      · exact Or.inl equal
      · exact ((valueOrdinal chosenValue).not_mem_self
          ((witness.order y chosen least least yValue chosenValue).mp second)).elim
    · exact Or.inr ((witness.order chosen y least b chosenValue yValue).mpr before)

end OpenTuring.SquareRepresentation.SquareContext
