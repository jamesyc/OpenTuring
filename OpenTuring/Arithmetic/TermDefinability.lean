module
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Term.Typed

/-! Evaluation of a fixed arithmetic term at a coded vector is an
arithmetically definable operation. The vector entries need not be standard
numbers. This concerns fixed polynomial syntax, not an arithmetic truth
predicate for varying formula codes. -/
@[expose] public section
namespace OpenTuring.ArithmeticModel.TermDefinability
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def value {n : Nat} (term : ArithmeticSemiterm Empty n) (environment : V) : V :=
  term.val (fun i => environment.[(i.val : V)]) Empty.elim

instance value_definable {n : Nat} (term : ArithmeticSemiterm Empty n) :
    𝚺ᴬ₁-Function₁ (value (V := V) term) := by
  induction term with
  | bvar i =>
    change 𝚺ᴬ₁-Function₁ (fun environment : V => environment.[(i.val : V)])
    definability
  | fvar i => exact i.elim
  | func symbol arguments ih =>
    cases symbol with
    | zero =>
      change 𝚺ᴬ₁-Function₁ (fun _ : V => 0)
      definability
    | one =>
      change 𝚺ᴬ₁-Function₁ (fun _ : V => 1)
      definability
    | add =>
      change 𝚺ᴬ₁-Function₁ (fun environment : V =>
        value (arguments 0) environment + value (arguments 1) environment)
      let := ih 0
      let := ih 1
      definability
    | mul =>
      change 𝚺ᴬ₁-Function₁ (fun environment : V =>
        value (arguments 0) environment * value (arguments 1) environment)
      let := ih 0
      let := ih 1
      definability

theorem value_matrix {n : Nat} (term : ArithmeticSemiterm Empty n) (values : Fin n → V) :
    value term (matrixToVec values) = term.val values Empty.elim := by
  unfold value
  congr 1
  funext i
  simp

end OpenTuring.ArithmeticModel.TermDefinability
