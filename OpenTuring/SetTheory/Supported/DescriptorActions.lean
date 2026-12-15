module
public import OpenTuring.SetTheory.Supported.AutomorphismOperations

/-! Actual token automorphisms preserve every eligible descriptor. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem Descriptor.map {pool books level graph code first second : V}
    (auto : Automorphism pool books level graph) (descriptor : Descriptor pool books level code first)
    (maps : MapsTuple graph first second) : Descriptor pool books level code second := by
  obtain ⟨typed, actual, signature⟩ := auto.toPartialIso.map_tuple descriptor.tuple
    (auto.domain_eq.symm ▸ descriptor.tuple.entries)
  have same := maps.unique auto.function actual
  exact same.symm ▸ descriptor.replace_tuple typed signature

end OpenTuring.SetTheory.Supported
