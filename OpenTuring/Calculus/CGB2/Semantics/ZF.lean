module
public import OpenTuring.Calculus.CGB2.Semantics.GateValidity
public import OpenTuring.SetTheory.GateModel.OfZF

/-! ZF supplies the generic gate-hull capability. -/
@[expose] public section
namespace OpenTuring.Calculus.CGB2.Semantics
open OpenTuring.GateModel FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V]
local notation "E" => (fun x y : V => x ∈ y)

/-- Native gate validity follows from ordinary ZF on the original membership
structure, using the shared Scott-hull construction. -/
theorem gateValid_of_ZF [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] : GateValid E := by
  have : GateHull V := gateHull_of_ZF
  exact gateValid_of_gateHull


end OpenTuring.Calculus.CGB2.Semantics
