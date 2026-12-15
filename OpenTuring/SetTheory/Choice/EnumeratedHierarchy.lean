module
public import OpenTuring.SetTheory.Choice.SingletonCovers
public import OpenTuring.SetTheory.Choice.OrdinalEnumeration

/-! A verified enumeration attached to each level of an exhaustive
internal hierarchy supplies Choice.  The state graphs are actual sets. -/
@[expose] public section

namespace OpenTuring.SetTheory.Choice

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory

variable (V : Type) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

structure EnumeratedHierarchy where
  state : V → V
  state_defined : ℒₛₑₜ-function₁[V] state
  covers : ∀ α : Ordinal V,
    CoverCode (1 : V) (kpair.π₁ (state α)) (kpair.π₂ (state α))
  transitive : ∀ α : Ordinal V, IsTransitive (kpair.π₁ (state α))
  monotone : ∀ α β : Ordinal V, α ≤ β →
    kpair.π₁ (state α) ⊆ kpair.π₁ (state β)
  membersEarlier : ∀ α : Ordinal V, ∀ x y : V,
    y ∈ kpair.π₁ (state α) → x ∈ y →
    ∃ β : Ordinal V, β < α ∧ x ∈ kpair.π₁ (state β)
  exhaustive : ∀ x : V, ∃ α : Ordinal V, x ∈ kpair.π₁ (state α)

namespace EnumeratedHierarchy

variable {V} (h : EnumeratedHierarchy V)

noncomputable def stage (index : V) : V := kpair.π₁ (h.state index)

theorem stage_defined : ℒₛₑₜ-function₁[V] h.stage := by
  let stateDef := h.state_defined
  unfold stage
  definability

include h

theorem ordinal_enumeration (A : V) (populated : IsNonempty A) :
    ∃ α : Ordinal V, ∃ f ∈ A ^ (α : V), range f = A := by
  obtain ⟨β, member⟩ := h.exhaustive A
  have included : A ⊆ kpair.π₁ (h.state β) :=
    (h.transitive β).transitive A member
  exact ((h.covers β).cover.subset included populated).one_enumeration

theorem choice : V↓[ℒₛₑₜ] ⊧ Axiom.choice :=
  choice_of_ordinal_enumerations h.ordinal_enumeration

end EnumeratedHierarchy
end OpenTuring.SetTheory.Choice
