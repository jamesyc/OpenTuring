module
public import OpenTuring.SetTheory.Graphs.RelationImages
public import Foundation.FirstOrder.SetTheory.ZF.ZF

/-! Replacement by an injective definable map reflects equality and
setwise stability. Commuting represented graph actions suffice; no
external quotient or arbitrary-function representation is required. -/
@[expose] public section
namespace OpenTuring.SetTheory.Graphs
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem replacement_injective (map : V → V) (defined : ℒₛₑₜ-function₁[V] map)
    (injective : Function.Injective map) {first second : V}
    (same : repl map defined first = repl map defined second) : first = second := by
  have forward {one two : V} (equal : repl map defined one = repl map defined two) : one ⊆ two := by
    intro point member
    have image : map point ∈ repl map defined two := equal ▸ (repl_spec defined).mpr ⟨point, member, rfl⟩
    obtain ⟨other, otherIn, equal⟩ := (repl_spec defined).mp image
    exact (injective equal).symm ▸ otherIn
  exact subset_antisymm (forward same) (forward same.symm)

theorem relationImage_replacement {carrier source lower upper : V}
    (function : lower ∈ carrier ^ carrier) (upperFunction : IsFunction upper)
    (map : V → V) (defined : ℒₛₑₜ-function₁[V] map)
    (commutes : ∀ point ∈ carrier, ∀ target, (⟨point, target⟩ₖ : V) ∈ lower →
      (⟨map point, map target⟩ₖ : V) ∈ upper)
    (typed : source ⊆ carrier) :
    image upper (repl map defined source) = repl map defined (image lower source) := by
  let _ := upperFunction
  apply mem_ext_iff.mpr
  intro target
  constructor
  · intro member
    obtain ⟨original, originalIn, edge⟩ := mem_relationImage.mp member
    obtain ⟨point, pointIn, rfl⟩ := (repl_spec defined).mp originalIn
    obtain ⟨mapped, _, lowerEdge⟩ := exists_of_mem_function function point (typed point pointIn)
    exact (repl_spec defined).mpr ⟨mapped, mem_relationImage.mpr ⟨point, pointIn, lowerEdge⟩,
      IsFunction.unique edge (commutes point (typed point pointIn) mapped lowerEdge)⟩
  · intro member
    obtain ⟨mapped, mappedIn, rfl⟩ := (repl_spec defined).mp member
    obtain ⟨point, pointIn, lowerEdge⟩ := mem_relationImage.mp mappedIn
    exact mem_relationImage.mpr ⟨map point, (repl_spec defined).mpr ⟨point, pointIn, rfl⟩,
      commutes point (typed point pointIn) mapped lowerEdge⟩

theorem image_stable_of_replacement {carrier source lower upper : V}
    (function : lower ∈ carrier ^ carrier) (upperFunction : IsFunction upper)
    (map : V → V) (defined : ℒₛₑₜ-function₁[V] map) (injective : Function.Injective map)
    (commutes : ∀ point ∈ carrier, ∀ target, (⟨point, target⟩ₖ : V) ∈ lower →
      (⟨map point, map target⟩ₖ : V) ∈ upper)
    (typed : source ⊆ carrier)
    (stable : image upper (repl map defined source) = repl map defined source) :
    image lower source = source :=
  replacement_injective map defined injective ((relationImage_replacement function upperFunction map defined commutes typed).symm.trans stable)

end OpenTuring.SetTheory.Graphs
