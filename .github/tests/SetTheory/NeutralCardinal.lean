module
import OpenTuring.SetTheory.Membership.Cardinal

set_option warningAsError true in
assert_not_imported OpenTuring.SetTheory.Order.WellOrdering OpenTuring.SetTheory.Square.SquareAxioms

open OpenTuring.SetTheory.Membership

example {V : Type} {E : V → V → Prop} (separate : Separation E (PureBinary E))
    {a o : V} (representative : OrdinalRepresentative E a o) :
    ∃ k, InitialOrdinal E a k :=
  initialOrdinal_exists separate representative
