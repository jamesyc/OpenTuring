module
public import Foundation.FirstOrder.SetTheory.ZF.ZF
public import OpenTuring.Theory.ZF.Axioms
public import OpenTuring.Theory.I3.Model
public import OpenTuring.SetTheory.Choice.Membership

open OpenTuring.Logic.Membership

/-! The membership-calculus I₃ sentence over ZF with pointed ω-dependent choice. -/
@[expose] public section

open OpenTuring.Theory.I3

namespace OpenTuring.Theory.I3

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.Logic.FirstOrder.Internal (HasI3)
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Choice (PointedDC)
open OpenTuring.SetTheory.Choice.Membership (pointedDCAxiom pointedDCAxiom_eval)

def zfPointedDCI3 : OpenTuring.Logic.Membership.Theory :=
  OpenTuring.Theory.I3.Membership.withI3
    (OpenTuring.SetTheory.Choice.Membership.withPointedDC OpenTuring.Theory.ZF.Axiom)

theorem models_zfPointedDCI3_iff {V : Type u} (E : V → V → Prop) (inh : Nonempty V) :
    zfPointedDCI3.AssignmentValid E ↔
      OpenTuring.Theory.ZF.Model E ∧ (∀ env, OpenTuring.Logic.Membership.eval E pointedDCAxiom env) ∧ HasI3 E := by
  unfold zfPointedDCI3
  rw [OpenTuring.Theory.I3.Membership.models_withI3_iff _ inh,
    OpenTuring.SetTheory.Choice.Membership.withPointedDC,
    OpenTuring.Logic.Membership.Theory.assignmentValid_adjoin_iff]
  exact and_assoc

theorem models_zfPointedDCI3_iff_of_foundationZF {V : Type u}
    [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] :
    zfPointedDCI3.AssignmentValid (fun x y : V => x ∈ y) ↔
      OpenTuring.Theory.ZF.Model (fun x y : V => x ∈ y) ∧
        PointedDC V ∧ HasI3 (fun x y : V => x ∈ y) := by
  rw [models_zfPointedDCI3_iff _ inferInstance]
  refine and_congr Iff.rfl (and_congr ?_ Iff.rfl)
  exact OpenTuring.Logic.Membership.Theory.valid_iff_of_eval_iff (inferInstance : Nonempty V)
    (fun env => (pointedDCAxiom_eval env).trans OpenTuring.SetTheory.Choice.models_iff_pointed)

end OpenTuring.Theory.I3
