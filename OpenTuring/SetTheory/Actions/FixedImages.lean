module
public import OpenTuring.SetTheory.Actions.Permutations

/-! A set fixed pointwise by a represented function is fixed setwise. -/
@[expose] public section

namespace OpenTuring.SetTheory.Actions

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

theorem Fixes.image_eq {graph points : V} (function : IsFunction graph) (fixed : Fixes graph points) :
    image graph points = points := by
  let _ := function
  apply mem_ext_iff.mpr
  intro target
  constructor
  · intro member
    obtain ⟨source, sourceIn, edge⟩ := mem_relationImage.mp member
    exact (IsFunction.unique edge (fixed source sourceIn)).symm ▸ sourceIn
  · exact fun member => mem_relationImage.mpr ⟨target, member, fixed target member⟩

end OpenTuring.SetTheory.Actions
