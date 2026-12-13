module
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Theory

/-! Uniformly represented functions on codes in models of arithmetic. -/
@[expose] public section
namespace OpenTuring.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

/-- A function on every model of `IΣ₁`, represented by one uniform Σ₁ graph.
No source language, target language, proof system, or set theory is fixed here. -/
structure CodeFunction where
  graph : 𝚺ᴬ₁.Semisentence 2
  f : ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁], V → V
  defined : ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁], 𝚺ᴬ₁-Function₁ (f V) via graph

namespace CodeFunction
/-- The identity function on codes. -/
def identity : CodeFunction where
  graph := .mkSigma “y x. y = x”
  f _ _ _ := id
  defined _ _ _ := .mk fun v => by simp

/-- Composition of uniformly represented code functions. -/
noncomputable def comp (second first : CodeFunction) : CodeFunction where
  graph := .mkSigma “out input. ∃ middle, !first.graph middle input ∧ !second.graph out middle”
  f V _ _ := second.f V ∘ first.f V
  defined V _ _ := .mk fun v => by
    simp [(first.defined V).iff, (second.defined V).iff, Function.comp_def]
end CodeFunction
end OpenTuring.Arithmetic
