module
public import Foundation.FirstOrder.SetTheory.Ordinal

/-! A subclass closed under membership inherits the ambient subset and
transitivity relations. No defining formula or model axioms are needed. -/
public section
namespace OpenTuring.SetTheory.Classes
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

class MembershipClosed {V : Type} [SetStructure V] (P : V → Prop) : Prop where
  mem {a b : V} : P a → b ∈ a → P b

namespace TransitiveClass
variable {V : Type} [SetStructure V] {P : V → Prop} [MembershipClosed P]

instance (priority := low) (Q : V → Prop) [MembershipClosed Q] : SetStructure (Subtype Q) where
  mem y x := x.val ∈ y.val

theorem subset_iff (a b : Subtype P) : a ⊆ b ↔ a.val ⊆ b.val :=
  ⟨fun h x hx => h ⟨x, MembershipClosed.mem a.property hx⟩ hx, fun h x hx => h x.val hx⟩

theorem transitive_iff (a : Subtype P) : IsTransitive a ↔ IsTransitive a.val := by
  constructor
  · intro h
    constructor
    intro z hz w hw
    let x : Subtype P := ⟨z, MembershipClosed.mem a.property hz⟩
    let y : Subtype P := ⟨w, MembershipClosed.mem x.property hw⟩
    exact h.transitive x hz y hw
  · exact fun h => ⟨fun z hz w hw => h.transitive z.val hz w.val hw⟩

end TransitiveClass
end OpenTuring.SetTheory.Classes
