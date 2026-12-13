module
public import Foundation.FirstOrder.SetTheory.Basic.Model
@[expose] public section

namespace OpenTuring.SetTheory.Choice
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V]

/-- Select a unique successor whenever one exists, on a closed domain
containing a designated starting point. No set-theory or Choice axiom is assumed. -/
def ClosedSelection (edge : V → V → V → Prop) : Prop :=
  ∀ r a : V, ∃ g D : V, (a ∈ D ∧ g ⊆ r) ∧
    ∀ x ∈ D, (∃ z, edge r x z) → ∃ y ∈ D, edge g x y ∧ ∀ z, edge g x z → z = y


end OpenTuring.SetTheory.Choice
