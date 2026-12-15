module
import OTAxiomCheck
import OpenTuring.SetTheory.Classes.PreparationFiniteAvoidance
import OpenTuring.SetTheory.Classes.TransitiveClassFinite

set_option warningAsError true
assert_not_imported OpenTuring.Theory.NF.Axioms OpenTuring.Theory.NFU.Semantics
  OpenTuring.Theory.I0.UltrapowerSemantics OpenTuring.Machine.PartialRun

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.Calculus.RelationEquations
open OpenTuring.SquareRepresentation OpenTuring.SetTheory.Classes OpenTuring.SetTheory.Order

/- The finite obstruction belongs to a transitive inner model, while
preparation and its arbitrarily long samples live in the ambient model.
The proof transfers the actual injection and the same internal omega. -/
example {A : Type u} {V : Type} {M : Algebra A} (N : SquareContext M V)
    [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    {P : V → Prop} [TransitiveClass P] [Nonempty (Subtype P)] [(Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (membership : ∀ x y : V, N.mem x y ↔ x ∈ y) (hasOmega : P (ω : V))
    {host q : A} {n palette delta f table first second dividing : V} {bad : Subtype P}
    (prepared : N.PreparationWitness host q (ω : V) n palette delta f table first second dividing)
    (finite : InternallyFinite bad) :
    ∃ marker, N.mem marker first ∧ N.mem marker dividing ∧ marker ∉ bad.val :=
  prepared.marker_exists_outside_finite N membership
    (TransitiveClass.internallyFinite_val hasOmega finite)

run_cmd OTAxiomCheck.check .subset OTAxiomCheck.standard [
  `OpenTuring.SetTheory.Classes.TransitiveClass.injective_val,
  `OpenTuring.SetTheory.Classes.TransitiveClass.cardLE_val,
  `OpenTuring.SetTheory.Classes.TransitiveClass.internallyFinite_val,
  `OpenTuring.SquareRepresentation.SquareContext.OrderTypeWitness.height_cardLE,
  `OpenTuring.SquareRepresentation.SquareContext.LongHostedSamples.exists_outside_finite,
  `OpenTuring.SquareRepresentation.SquareContext.LongHostedSamples.constant_membership_false,
  `OpenTuring.SquareRepresentation.SquareContext.PreparationWitness.marker_exists_outside_finite,
  `OpenTuring.SquareRepresentation.SquareContext.PreparationWitness.marker_membership_false]
