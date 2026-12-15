module
public import OpenTuring.SetTheory.Square.FoundationOperations
public import OpenTuring.SetTheory.Order.OrderType

/-! One fixed membership formula for the existing internal order-type
witness, specialized to membership as the source order. The graph and all
its quantifiers remain inside the supplied membership model. -/
@[expose] public section
namespace OpenTuring.SetTheory.Order
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

def membershipOrderTypeDef : SetTheorySemisentence 2 :=
  f“source height. !IsOrdinal.dfn height ∧ ∃ f,
    !IsFunction.dfn f ∧ !domain.dfn source f ∧
      (∀ y, y ∈ height ↔ ∃ x, !kpair.dfn x y ∈ f) ∧
        ∀ x₁ x₂ y₁ y₂, !kpair.dfn x₁ y₁ ∈ f → !kpair.dfn x₂ y₂ ∈ f →
          (x₁ ∈ x₂ ↔ y₁ ∈ y₂)”

end OpenTuring.SetTheory.Order

namespace OpenTuring.SquareRepresentation.SquareContext
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.Calculus.RelationEquations
open OpenTuring.SetTheory.Order
variable {A : Type u} {V : Type} {M : Algebra A} (N : SquareContext M V)
variable [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable (membership : ∀ x y : V, N.mem x y ↔ x ∈ y)

include membership in
theorem membershipOrderType_defines :
    Defined (fun v : Fin 2 → V => N.OrderType N.mem (v 0) (v 1)) membershipOrderTypeDef :=
  .mk fun v => by
    simp [membershipOrderTypeDef, IsOrdinal.defined.iff, IsFunction.defined.iff,
      domain.defined.iff, kpair.defined.iff]
    change (IsOrdinal (v 1) ∧ ∃ f, IsFunction f ∧ v 0 = SetTheory.domain f ∧
      (∀ y, y ∈ v 1 ↔ ∃ x, (⟨x,y⟩ₖ : V) ∈ f) ∧
      ∀ x₁ x₂ y₁ y₂, (⟨x₁,y₁⟩ₖ : V) ∈ f → (⟨x₂,y₂⟩ₖ : V) ∈ f →
        (x₁ ∈ x₂ ↔ y₁ ∈ y₂)) ↔ _
    constructor
    · rintro ⟨ordinal, f, function, domain, onto, order⟩
      refine ⟨f, N.internal_ordinal_of_foundation membership ordinal,
        (N.foundation_functionOn_iff membership f (v 0)).mpr ⟨function,domain.symm⟩, ?_, ?_⟩
      · intro y
        exact (membership y (v 1)).trans ((onto y).trans (exists_congr fun x =>
          (N.foundation_at_iff membership f x y).symm))
      · intro x₁ x₂ y₁ y₂ first second
        exact (membership x₁ x₂).trans ((order _ _ _ _
          ((N.foundation_at_iff membership _ _ _).mp first)
          ((N.foundation_at_iff membership _ _ _).mp second)).trans (membership y₁ y₂).symm)
    · rintro ⟨f, witness⟩
      obtain ⟨function, domain⟩ := (N.foundation_functionOn_iff membership _ _).mp witness.functionOn
      refine ⟨N.foundation_ordinal_of_internal membership witness.ordinal, f, function, domain.symm, ?_, ?_⟩
      · intro y
        exact (membership y (v 1)).symm.trans ((witness.onto y).trans (exists_congr fun x =>
          N.foundation_at_iff membership f x y))
      · intro x₁ x₂ y₁ y₂ first second
        exact (membership x₁ x₂).symm.trans ((witness.order _ _ _ _
          ((N.foundation_at_iff membership _ _ _).mpr first)
          ((N.foundation_at_iff membership _ _ _).mpr second)).trans (membership y₁ y₂))

end OpenTuring.SquareRepresentation.SquareContext
