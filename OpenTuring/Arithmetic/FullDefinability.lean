module
public import Foundation.FirstOrder.Arithmetic.Definability
@[expose] public section

namespace OpenTuring.ArithmeticModel
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M]

/-- Forget a complexity bound while retaining the same defining formula. -/
theorem sigma_definable {n k : Nat} {P : (Fin k → M) → Prop}
    (defined : 𝚺ᴬ_[n].Definable P) : Language.Definable ℒₒᵣ P := by
  obtain ⟨φ,hφ⟩ := defined
  exact ⟨φ.val,hφ⟩

end OpenTuring.ArithmeticModel
