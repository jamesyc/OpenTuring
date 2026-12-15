module
public import OpenTuring.SetTheory.Order.FiniteInduction

/-! The represented union of an internally finite family of internally
finite sets is internally finite. -/
@[expose] public section

namespace OpenTuring.SetTheory.Order.InternallyFinite

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem sUnion {family : V} (finite : InternallyFinite family)
    (members : ∀ A ∈ family, InternallyFinite A) : InternallyFinite (⋃ˢ family) := by
  let P (family : V) := (∀ A ∈ family, InternallyFinite A) → InternallyFinite (⋃ˢ family)
  have defined : ℒₛₑₜ-predicate[V] P := by
    let finiteDef := internallyFinite_defined (V := V)
    unfold P
    definability
  have result : P family := by
    apply finite.induction defined
    · intro _
      simpa only [sUnion_empty_eq_empty] using (InternallyFinite.empty (V := V))
    · intro previous _ old next all
      have finiteNext := all next (mem_insert.mpr (.inl rfl))
      have finiteOld := old (fun A member => all A (mem_insert.mpr (.inr member)))
      simpa only [sUnion_insert] using finiteNext.union finiteOld
  exact result members

end OpenTuring.SetTheory.Order.InternallyFinite
