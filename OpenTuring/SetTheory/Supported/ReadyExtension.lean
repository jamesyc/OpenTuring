module
public import OpenTuring.SetTheory.Supported.AtomExtension
public import OpenTuring.SetTheory.Supported.UncolouredExtension
public import OpenTuring.SetTheory.Supported.ColouredExtension

/-! Once a token's coordinates are in the old domain, the atom,
uncoloured-label, and coloured-label constructions give its extension. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem ready_extension {order : DefinableGlobalWellOrder V} {pool books level graph source : V}
    (closed : ClosedPool order pool) (index : level ∈ pool) (graphIn : graph ∈ pool)
    (iso : PartialIso pool books level graph) (typed : TokenAt pool level source)
    (covered : coordinateChildren pool books level source ⊆ domain graph) :
    ∃ next ∈ pool, PartialIso pool books level next ∧ graph ⊆ next ∧ source ∈ domain next := by
  by_cases present : source ∈ domain graph
  · exact ⟨graph, graphIn, iso, subset_refl graph, present⟩
  have matched : ∃ target ∈ pool, PartialIso pool books level (insert (⟨source, target⟩ₖ : V) graph) ∧
      insert (⟨source, target⟩ₖ : V) graph ∈ pool ∧ tokenVertex target ∉ (∅ : V) := by
    rcases typed.sort with atom | label
    · exact atom_extension_exists closed index graphIn iso typed atom present closed.empty
    · by_cases coloured : Coloured pool books level source
      · exact coloured_extension_exists closed index graphIn iso coloured covered present closed.empty
      · exact uncoloured_extension_exists closed index graphIn iso typed label coloured present closed.empty
  obtain ⟨target, _, extension, nextIn, _⟩ := matched
  exact ⟨insert (⟨source, target⟩ₖ : V) graph, nextIn, extension,
    fun _ member => mem_insert.mpr (.inr member), by rw [domain_insert]; exact mem_insert.mpr (.inl rfl)⟩

end OpenTuring.SetTheory.Supported
