module
import OpenTuring.Theory.I3.Model

set_option warningAsError true

assert_not_imported OpenTuring.Theory.ZF.Axioms OpenTuring.Theory.I3.NamedModels

open OpenTuring.Logic.Membership
open OpenTuring.Logic.FirstOrder.Internal (HasI3)

universe u

example (T : Theory) (M : Theory.NonemptyModel.{u} T) : T.Consistent :=
  M.consistent

example (T : Theory) (E : Type → Type → Prop) :
    (OpenTuring.Theory.I3.Membership.withI3 T).AssignmentValid E ↔ T.AssignmentValid E ∧ HasI3 E :=
  OpenTuring.Theory.I3.Membership.models_withI3_iff T ⟨Nat⟩
