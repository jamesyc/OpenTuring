module
public import Foundation.FirstOrder.Arithmetic.R0.Basic
public import Foundation.FirstOrder.Arithmetic.Schemata
@[expose] public section

namespace OpenTuring.ArithmeticModel
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

/-- A uniform Σ₁ graph determines the same values on standard numerals in
all arithmetic models. No induction on a nonstandard element is involved. -/
theorem function_numerals {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    {n : Nat} (graph : 𝚺ᴬ₁.Semisentence (n + 1))
    (standard : (Fin n → Nat) → Nat) (internal : (Fin n → V) → V)
    (standard_defined : FFL.FirstOrder.Bounding.HierarchySymbol.DefinedFunction standard graph)
    (internal_defined : FFL.FirstOrder.Bounding.HierarchySymbol.DefinedFunction internal graph)
    (args : Fin n → Nat) :
    internal (fun i => (args i : V)) = (standard args : V) := by
  have true_graph : graph.val.Evalb (standard args :> args) :=
    standard_defined.iff.mpr rfl
  have transported := bold_sigma_one_completeness' (M := V) (by simp) true_graph
  have evaluated : graph.val.Evalb ((standard args : V) :> fun i => (args i : V)) := by
    simpa only [Function.comp_def,numeral_eq_natCast,Matrix.comp_vecCons] using transported
  exact (internal_defined.iff.mp evaluated).symm

end OpenTuring.ArithmeticModel
