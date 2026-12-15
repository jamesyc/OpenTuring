module

public import OpenTuring.Theory.NFU.FoundationZF
public import OpenTuring.SetTheory.Classes.RelativeConstructibleModel

/-! The constructible universe inside the fixed graph-type model.

This optional adapter reuses the existing relative constructible hierarchy.
The fixed graph-type carrier and its ZF axioms have already been constructed
from core NFU, adjunction Infinity, and full CS. No external well-foundedness
of that carrier is required. This module asserts ZF, not Choice or a
condensation theorem for the constructible levels.
-/
@[expose] public section
namespace OpenTuring.Theory.NFU.SetModel
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Classes
variable {V : Type} {S : V → Prop} {E : V → V → Prop} [Nonempty V]
variable (model : SetModel S E)

/-- Every relative constructible class of the fixed universe satisfies ZF.
The base parameter is retained explicitly. -/
theorem fixed_constructibleZF (cs : OpenTuring.SetTheory.Cantorian.Axiom E)
    (infinity : OpenTuring.SetTheory.Membership.AdjunctionInfinity E)
    (base : model.FixedPoint) :
    letI := model.fixed_foundationZF cs infinity
    (ConstructiblePoint base)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := by
  let := model.fixed_foundationZF cs infinity
  exact class_zf base

end OpenTuring.Theory.NFU.SetModel
