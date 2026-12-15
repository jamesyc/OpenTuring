module

public import OpenTuring.Theory.NFU.FixedZF
public import OpenTuring.Theory.NFU.FoundationMembership
public import OpenTuring.Theory.ZF.FoundationModels

/-! Optional adapter from the constructed fixed graph-type universe to the
existing Foundation ZF API. The graph and class constructions themselves do
not depend on this adapter or on Foundation.
-/
@[expose] public section
namespace OpenTuring.Theory.NFU.SetModel
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
variable {V : Type} {S : V → Prop} {E : V → V → Prop} [Nonempty V]
variable (model : SetModel S E)

theorem fixed_foundationZF (cs : OpenTuring.SetTheory.Cantorian.Axiom E)
    (infinity : OpenTuring.SetTheory.Membership.AdjunctionInfinity E) :
    model.FixedPoint↓[ℒₛₑₜ] ⊧* 𝗭𝗙 :=
  OpenTuring.Theory.ZF.models_foundationZF_of_satisfiesZF (model.fixed_zf cs infinity)

end OpenTuring.Theory.NFU.SetModel
