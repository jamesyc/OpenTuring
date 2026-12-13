module
public import OpenTuring.SetTheory.GateModel.Hull
public import OpenTuring.SetTheory.Hulls.ScottHull
@[expose] public section

namespace OpenTuring.GateModel
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V]

/-- Scott's definable hull construction realizes the shared hull interface
in every ZF model, without an object-theoretic Choice assumption. -/
theorem gateHull_of_ZF [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] : GateHull V :=
  ⟨OpenTuring.SetTheory.Hulls.binary_pointed_hull⟩

end OpenTuring.GateModel
