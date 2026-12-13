module
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Term.Functions
@[expose] public section

namespace OpenTuring.FirstOrder

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

/-- A coded language has no function symbols, including at nonstandard codes. -/
class RelationalLanguage (L : Language) (V : Type*) [L.Encodable]
    [L.LORDefinable] [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] : Prop where
  noFunc : ∀ k f : V, ¬ L.IsFunc k f

end OpenTuring.FirstOrder
