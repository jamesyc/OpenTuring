module
public import OpenTuring.Theory.NF.FinitePresentation.Foundation.Theory
public import OpenTuring.FirstOrder.MembershipLanguage
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Theory

/-! The arithmetic axiom recognizer for the fixed finite pure-NF presentation.
It is the existing literal-list recognizer, not a recognizer for the unbounded
stratified-comprehension schema. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FinitePresentation.Foundation
open FFL FFL.FirstOrder

noncomputable instance : theory.Δ₁ := Theory.Δ₁.ofList sentences

end OpenTuring.Theory.NF.FinitePresentation.Foundation
