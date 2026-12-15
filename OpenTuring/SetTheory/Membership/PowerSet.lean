module
public import OpenTuring.SetTheory.Membership.Context

/-! Exact powerset specification over an arbitrary membership relation. -/
@[expose] public section

namespace OpenTuring.SetTheory.Membership

variable {V : Type u} {E : V → V → Prop}

def PowerSet (E : V → V → Prop) (source power : V) : Prop :=
  ∀ a, E a power ↔ Subset E a source

theorem PowerSet.unique (extensional : OpenTuring.Logic.FirstOrder.Internal.Extensional E)
    {source a b : V} (first : PowerSet E source a) (second : PowerSet E source b) : a = b :=
  extensional a b (fun x => (first x).trans (second x).symm)

end OpenTuring.SetTheory.Membership
