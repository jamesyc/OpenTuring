module
import OpenTuring.SetTheory.Membership.GraphRestriction

set_option warningAsError true in
assert_not_imported Foundation OpenTuring.SetTheory.Square.Context OpenTuring.Theory.ZF.Axioms
  OpenTuring.Logic.History OpenTuring.SetTheory.Arithmetic.Internal

open OpenTuring.SetTheory.Membership OpenTuring.SetTheory.Arithmetic
universe u
variable {V : Type u} {E r : V → V → Prop} {a b f g x y : V}

-- An arbitrary relation, without any set-model operations, supports these laws.
example (order : WellOrderOn E r a) (inside : Subset E b a) : WellOrderOn E r b :=
  order.restrict inside

example (restriction : Restricts E f a g) : At E g x y ↔ E x a ∧ At E f x y :=
  restriction.value
