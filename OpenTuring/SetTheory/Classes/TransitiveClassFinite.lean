module
public import OpenTuring.SetTheory.Classes.TransitiveClassGraphs
public import OpenTuring.SetTheory.Order.FiniteSets

/-! An actual finite injection in a transitive inner set model remains
an injection in the ambient model. Absolute omega therefore transfers
internal finiteness, including nonstandard finite cardinal bounds. -/
@[expose] public section
namespace OpenTuring.SetTheory.Classes.TransitiveClass
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {P : V → Prop} [TransitiveClass P] [Nonempty (Subtype P)] [(Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem injective_val {graph : Subtype P} (injective : Injective graph) : Injective graph.val := by
  intro first second target one two
  obtain ⟨firstIn, targetIn⟩ := pair_components graph one
  obtain ⟨secondIn, _⟩ := pair_components graph two
  exact congrArg Subtype.val (injective ⟨first, firstIn⟩ ⟨second, secondIn⟩ ⟨target, targetIn⟩
    ((entry_iff graph ⟨first, firstIn⟩ ⟨target, targetIn⟩).mpr one)
    ((entry_iff graph ⟨second, secondIn⟩ ⟨target, targetIn⟩).mpr two))

theorem cardLE_val {source target : Subtype P} (injection : source ≤# target) :
    source.val ≤# target.val := by
  obtain ⟨graph, function, injective⟩ := injection
  exact ⟨graph.val, (function_iff graph source target).mp function, injective_val injective⟩

theorem internallyFinite_val (hasOmega : P (ω : V)) {set : Subtype P}
    (finite : InternallyFinite set) : InternallyFinite set.val := by
  obtain ⟨bound, natural, injection⟩ := finite
  exact ⟨bound.val, (omega_val hasOmega) ▸ natural, cardLE_val injection⟩

end OpenTuring.SetTheory.Classes.TransitiveClass
