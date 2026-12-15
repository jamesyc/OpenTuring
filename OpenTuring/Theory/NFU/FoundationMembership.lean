module
public import OpenTuring.Theory.NFU.FixedDomain
public import Foundation.FirstOrder.SetTheory.Basic.Model

/-! The constructed fixed domain as an ordinary membership structure.
This adapter adds no ZF axiom, Infinity assumption, or Cantorian axiom. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.SetModel
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
variable {V : Type u} {S : V → Prop} {E : V → V → Prop} [Nonempty V]
variable (model : SetModel S E)

noncomputable instance fixedSetStructure : SetStructure model.FixedPoint :=
  ⟨fun y x => model.FixedMembership x y⟩

end OpenTuring.Theory.NFU.SetModel
