module
public import OpenTuring.Theory.NFU.Foundation.Coding
public import OpenTuring.FirstOrder.RelationalLanguage

/-! The NFU source language has no function symbols even at arbitrary
internal codes of an arithmetic model. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.Foundation
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
theorem no_function_symbol (arity symbol : V) : ¬language.IsFunc arity symbol := by
  change ¬(V ⊧/![arity,symbol] (⊥ : ArithmeticSemisentence 2))
  simp

instance : OpenTuring.FirstOrder.RelationalLanguage language V where
  noFunc := no_function_symbol

end OpenTuring.Theory.NFU.Foundation
