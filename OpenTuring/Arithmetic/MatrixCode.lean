module
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Term.Typed

/-! Coding a fixed finite family of definable arithmetic functions. -/
@[expose] public section
namespace OpenTuring.Arithmetic.MatrixCode
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type u} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- The arity is fixed; the input and every coded entry range over the
arithmetic model, and need not be standard natural numbers. -/
theorem definable {n : Nat} (fields : Fin n → V → V)
    (defined : ∀ i, 𝚺ᴬ₁-Function₁ (fields i)) :
    𝚺ᴬ₁-Function₁ (fun x => matrixToVec (fun i => fields i x)) := by
  induction n with
  | zero => simp only [matrixToVec_nil]; definability
  | succ n ih =>
    have head := defined 0
    have tail := ih (fun i => fields i.succ) (fun i => defined i.succ)
    simp only [matrixToVec_succ,Matrix.vecHead,Matrix.vecTail]
    definability

end OpenTuring.Arithmetic.MatrixCode
