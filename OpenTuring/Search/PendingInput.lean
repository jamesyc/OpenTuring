module
public import Foundation.FirstOrder.Arithmetic.Schemata

@[expose] public section
namespace OpenTuring.Search.ModelScheduler
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Restart at the next index if the pending stream is empty. -/
noncomputable def nextIndex (index pending : M) : M := if pending = 0 then index + 1 else index

noncomputable def pendingInput (index pending : M) : M := if pending = 0 then index else pending - 1

end OpenTuring.Search.ModelScheduler
