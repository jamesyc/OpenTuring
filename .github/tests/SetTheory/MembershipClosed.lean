module
import OpenTuring.SetTheory.Classes.MembershipClosed

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory OpenTuring.SetTheory.Classes

example {V : Type} [SetStructure V] {P : V → Prop} [MembershipClosed P]
    (a b : Subtype P) : a ⊆ b ↔ a.val ⊆ b.val :=
  TransitiveClass.subset_iff a b
