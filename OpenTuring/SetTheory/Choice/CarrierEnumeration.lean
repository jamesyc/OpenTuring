module
public import OpenTuring.SetTheory.Choice.OrdinalEnumeration
public import OpenTuring.SetTheory.Choice.OrdinalCover

@[expose] public section
namespace OpenTuring.SetTheory.Choice

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Collapse (ordinal_product_enumeration)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- An enumerated carrier that covers every set together with an ordinal
supplies an ordinal enumeration of every nonempty set, hence Choice. -/
theorem choice_of_carrier_enumeration {X : V} (α : Ordinal V) {f : V} (function : f ∈ X ^ (α : V))
    (onto : range f = X)
    (covers : ∀ A : V, IsNonempty A → ∃ β : Ordinal V, ∃ q ∈ A ^ (X ×ˢ (β : V)), range q = A) :
    V↓[ℒₛₑₜ] ⊧ Axiom.choice := by
  apply choice_of_ordinal_enumerations
  intro A inhabited
  obtain ⟨β, q, valid, cover⟩ := covers A inhabited
  obtain ⟨γ, s, enumerates, exactS⟩ := ordinal_product_enumeration α β
  obtain ⟨p, product, exactP⟩ := product_surjection function onto (β : V)
  have composed := compose_function enumerates product
  exact ⟨γ, compose (compose s p) q, compose_function composed valid,
    compose_onto valid (compose_onto product exactS exactP) cover⟩

end OpenTuring.SetTheory.Choice
