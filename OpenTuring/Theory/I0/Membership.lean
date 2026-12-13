module
public import OpenTuring.Theory.I0.Axiom
public import OpenTuring.Logic.Membership.Foundation.Extensions

/-! The proper-ultrapower I₀ sentence over an arbitrary membership-calculus theory. -/
@[expose] public section
namespace OpenTuring.Theory.I0.Membership
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

def withI0 (base : OpenTuring.Logic.Membership.Theory) : OpenTuring.Logic.Membership.Theory :=
  OpenTuring.Logic.Membership.Foundation.adjoinMembership base properUltrapowerSentence

theorem models_withI0_iff {V : Type u} [SetStructure V] [Nonempty V]
    (base : OpenTuring.Logic.Membership.Theory) :
    (withI0 base).AssignmentValid (fun x y : V => x ∈ y) ↔
      base.AssignmentValid (fun x y : V => x ∈ y) ∧ V↓[ℒₛₑₜ] ⊧ properUltrapowerSentence :=
  OpenTuring.Logic.Membership.Foundation.models_adjoinMembership_iff base properUltrapowerSentence

end OpenTuring.Theory.I0.Membership
