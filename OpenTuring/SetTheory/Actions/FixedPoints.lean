module
public import OpenTuring.SetTheory.Graphs.ReverseGraph

/-! Pointwise fixation by represented graphs.  No particular group,
set theory extension, or supported structure is built into the predicate. -/
@[expose] public section

namespace OpenTuring.SetTheory.Actions

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

def Fixes (graph points : V) : Prop := ∀ point ∈ points, (⟨point, point⟩ₖ : V) ∈ graph

theorem fixes_defined : ℒₛₑₜ-relation[V] (Fixes : V → V → Prop) := by
  unfold Fixes
  definability

namespace Fixes

theorem mono {graph large small : V} (fixed : Fixes graph large) (subset : small ⊆ large) :
    Fixes graph small := fun point member => fixed point (subset point member)

theorem extend {first second points : V} (fixed : Fixes first points) (subset : first ⊆ second) :
    Fixes second points := fun point member => subset _ (fixed point member)

theorem identity (points : V) : Fixes (SetTheory.identity points) points :=
  fun _point member => kpair_mem_identity_iff.mpr ⟨member, rfl⟩

theorem reverse {graph points : V} (fixed : Fixes graph points) : Fixes (reverseGraph graph) points :=
  fun point member => reverseGraph_entry.mpr (fixed point member)

end Fixes

end OpenTuring.SetTheory.Actions
