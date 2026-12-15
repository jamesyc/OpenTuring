module
public import OpenTuring.SetTheory.Supported.InverseImages
public import OpenTuring.SetTheory.Supported.Retained
public import OpenTuring.SetTheory.Recursion.FiniteInverseChains.Maps

/-! Retention is invariant under the actual preobject image: its represented
terminating chain maps to another chain of exactly the same internal length. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions
open OpenTuring.SetTheory.Recursion.FiniteInverseChains

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem Retained.move {pool types books decoders height maps inverse object : V}
    (permutations : ∀ beta ∈ height, Permutation (typeAt pool types beta) (value maps beta))
    (reversed : ∀ beta ∈ height, value inverse beta = reverseGraph (value maps beta))
    (forward : AlternatesCompatible pool types books decoders height maps)
    (backward : AlternatesCompatible pool types books decoders height inverse)
    (retained : Retained pool types books decoders height object) :
    Retained pool types books decoders height (movePreobject maps object) := by
  obtain ⟨count, chain, even⟩ := retained.2
  have actualMap : ℒₛₑₜ-function₁[V] (movePreobject maps) :=
    Language.DefinableFunction₂.comp (F := movePreobject) (hF := movePreobject_defined)
      (Language.DefinableFunction.const maps) (Language.DefinableFunction.projection 0)
  have mapped : HasDepth (Inverse pool types books decoders height) (movePreobject maps object) count :=
    chain.map (domain := Preobject pool types height) (fun _ _ step => step.target)
      (movePreobject maps) actualMap (fun _ _ _ _ step => step.move permutations forward)
      (fun _ formed => inverse_terminal_image permutations reversed backward formed) retained.1
  exact ⟨retained.1.move permutations, count, mapped, even⟩

end OpenTuring.SetTheory.Supported
