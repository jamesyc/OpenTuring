module
public import OpenTuring.SetTheory.Choice.PointedSentence
public import OpenTuring.Logic.Membership.Extensions
public import OpenTuring.Logic.Membership.Foundation.Extensions

/-! Pointed dependent choice in the membership calculus, over an arbitrary base. -/
@[expose] public section
namespace OpenTuring.SetTheory.Choice.Membership

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.Logic.Membership
open OpenTuring.Logic.Membership.Foundation (fromFoundation fromFoundation_models)

/-- The same choice sentence, translated to membership syntax. -/
def pointedDCAxiom : OpenTuring.Logic.Membership.Formula :=
  (fromFoundation pointedSentence).formula

theorem pointedDCAxiom_closed : Closed pointedDCAxiom :=
  (fromFoundation pointedSentence).bound

def withPointedDC (base : OpenTuring.Logic.Membership.Theory) : OpenTuring.Logic.Membership.Theory :=
  OpenTuring.Logic.AxiomSet.adjoin base pointedDCAxiom

theorem pointedDCAxiom_eval {V : Type u} [SetStructure V] [Nonempty V] (env : Nat → V) :
    OpenTuring.Logic.Membership.eval (fun x y : V => x ∈ y) pointedDCAxiom env ↔
      V↓[ℒₛₑₜ] ⊧ pointedSentence :=
  fromFoundation_models pointedSentence env

/-- Zermelo set theory supplies the internal function and natural-number operations
used in the semantic formulation of pointed dependent choice. -/
theorem models_withPointedDC_iff_of_foundationZ {V : Type u}
    [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭] (base : OpenTuring.Logic.Membership.Theory) :
    (withPointedDC base).AssignmentValid (fun x y : V => x ∈ y) ↔
      base.AssignmentValid (fun x y : V => x ∈ y) ∧ PointedDC V := by
  rw [withPointedDC, OpenTuring.Logic.Membership.Theory.assignmentValid_adjoin_iff]
  exact and_congr Iff.rfl
    (OpenTuring.Logic.Membership.Theory.valid_iff_of_eval_iff (inferInstance : Nonempty V)
      (fun env => (pointedDCAxiom_eval env).trans models_iff_pointed))

end OpenTuring.SetTheory.Choice.Membership
