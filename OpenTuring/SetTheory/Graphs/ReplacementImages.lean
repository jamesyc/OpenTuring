module
public import OpenTuring.SetTheory.Graphs.RelationImages
public import Foundation.FirstOrder.SetTheory.ZF.ZF

/-! The direct image of a represented functional graph agrees with the
Replacement image of its actual definable value map. -/
@[expose] public section

namespace OpenTuring.SetTheory.Graphs

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem relationImage_eq_replacement {graph source : V} (function : IsFunction graph)
    (map : V → V) (defined : ℒₛₑₜ-function₁[V] map)
    (entries : ∀ x ∈ source, (⟨x, map x⟩ₖ : V) ∈ graph) : image graph source = repl map defined source := by
  let _ := function
  apply mem_ext_iff.mpr
  intro target
  rw [mem_relationImage, repl_spec]
  constructor
  · rintro ⟨x, inside, edge⟩
    exact ⟨x, inside, IsFunction.unique edge (entries x inside)⟩
  · rintro ⟨x, inside, rfl⟩
    exact ⟨x, inside, entries x inside⟩

end OpenTuring.SetTheory.Graphs
