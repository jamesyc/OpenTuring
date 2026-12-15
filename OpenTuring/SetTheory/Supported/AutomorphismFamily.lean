module
public import OpenTuring.SetTheory.Supported.AutomorphismOperations
public import OpenTuring.SetTheory.Actions.Support

/-! The actual automorphisms form an internally represented permutation
family; the neutral support algebra applies to this family directly. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem automorphism_family {order : DefinableGlobalWellOrder V} {pool level : V}
    (closed : ClosedPool order pool) (index : level ∈ pool) (books : V) :
    PermutationFamily (tokens pool level) (automorphisms pool books level) where
  permutation := fun graph member => ((mem_automorphisms pool books level graph).mp member).permutation
  identity_mem := (mem_automorphisms pool books level _).mpr (Automorphism.identity closed index books)
  compose_mem := fun first one second two => (mem_automorphisms pool books level _).mpr
    (((mem_automorphisms pool books level first).mp one).compose ((mem_automorphisms pool books level second).mp two))
  reverse_mem := fun graph member => (mem_automorphisms pool books level _).mpr
    ((mem_automorphisms pool books level graph).mp member).reverse

end OpenTuring.SetTheory.Supported
