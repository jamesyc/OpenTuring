module
import OpenTuring.Logic.Membership.Extensions
import OpenTuring.SetTheory.Choice.Membership
import OpenTuring.Theory.Berkeley.ZF
import OpenTuring.Theory.Berkeley.AxiomSemantics
import OpenTuring.Theory.ZF.FoundationModels
import Foundation.FirstOrder.SetTheory.ZF.Model

set_option warningAsError true

namespace FutureConsumer
open OpenTuring.Logic.Membership
open OpenTuring.SetTheory.Choice
open OpenTuring.Theory

private def withChoice : Theory := Membership.withPointedDC Berkeley.zfBerkeley

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory in
theorem berkeley_choice_iff {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭] :
    withChoice.AssignmentValid (fun x y : V => x ∈ y) ↔
      (ZF.Model (fun x y : V => x ∈ y) ∧
        ∃ ω δ, Berkeley.IsBerkeley (fun x y : V => x ∈ y) ω δ) ∧ PointedDC V := by
  unfold withChoice
  rw [Membership.models_withPointedDC_iff_of_foundationZ]
  apply and_congr_left'
  exact Berkeley.Membership.models_withBerkeley_iff ZF.Axiom inferInstance

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory in
theorem derive_pointed_choice {V : Type} [SetStructure V] [Nonempty V]
    (h : withChoice.AssignmentValid (fun x y : V => x ∈ y)) :
    ∃ z : (V↓[ℒₛₑₜ] ⊧* 𝗭), @PointedDC V _ _ z := by
  let E := fun x y : V => x ∈ y
  have hBerkeley := ((Theory.assignmentValid_adjoin_iff Berkeley.zfBerkeley
    Membership.pointedDCAxiom E).mp h).1
  have hbase : ZF.Model E :=
    ((Berkeley.Membership.models_withBerkeley_iff ZF.Axiom (inferInstance : Nonempty V)).mp hBerkeley).1
  let : V↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := ZF.models_foundationZF_of_satisfiesZF hbase
  let obs : V↓[ℒₛₑₜ] ⊧* 𝗭 := inferInstance
  exact ⟨obs, (berkeley_choice_iff.mp h).2⟩

end FutureConsumer
