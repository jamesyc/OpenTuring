module
import OpenTuring.Theory.I3.Pointed

open OpenTuring.Logic.Membership

set_option warningAsError true in
assert_not_imported OpenTuring.SetTheory.Choice.DependentChoice

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.Theory.I3
open OpenTuring.SetTheory.Choice.Membership

example : OpenTuring.Logic.Membership.Closed pointedDCAxiom :=
  pointedDCAxiom_closed

example {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] :
    zfPointedDCI3.AssignmentValid (fun x y : V => x ∈ y) ↔
      OpenTuring.Theory.ZF.Model (fun x y : V => x ∈ y) ∧
        OpenTuring.SetTheory.Choice.PointedDC V ∧
        OpenTuring.Logic.FirstOrder.Internal.HasI3 (fun x y : V => x ∈ y) :=
  models_zfPointedDCI3_iff_of_foundationZF
