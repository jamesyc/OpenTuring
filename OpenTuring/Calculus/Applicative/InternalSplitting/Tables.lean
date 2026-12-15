module
public import OpenTuring.Calculus.Applicative.InternalSplitting.Finite
public import OpenTuring.Arithmetic.FiniteComprehension

/-! Materialize a finite truth table for the relation produced by internal
splitting. The relation formula may have arbitrary arithmetic complexity.
The requested keys and the resulting table are both actual internal HFS
codes; all positive requests receive the required equality-or-constant split. -/
@[expose] public section
namespace OpenTuring.Calculus.Applicative.InternalSplitting.NumericalSignature
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable (s : NumericalSignature V)

theorem finite_table {base : V → V → Prop} (defined : ℒₒᵣ-relation base)
    (congruence : Splitting.Congruence s.positiveSignature (fun x y => base x.val y.val))
    (laws : Splitting.PositiveLaws s.positiveSignature (fun x y => base x.val y.val))
    (proper : Splitting.Proper (fun x y : Positive (V := V) => base x.val y.val))
    (keys : V) :
    ∃ testers table : V, s.Good base testers ∧
      (∀ key ∈ keys, 0 < π₁ key → 0 < π₂ key →
        s.Resolved base testers (π₁ key) (π₂ key)) ∧
      ∀ key ∈ keys, key ∈ table ↔ s.relationFamily base testers (π₁ key) (π₂ key) := by
  have positiveDefined : ℒₒᵣ-predicate (fun key : V => 0 < π₁ key ∧ 0 < π₂ key) := by
    definability
  obtain ⟨requests,requestsSpec⟩ := OpenTuring.ArithmeticModel.finite_comprehension positiveDefined keys
  obtain ⟨testers,good,resolved⟩ := s.finite_split defined congruence laws proper requests
    (fun key member => ((requestsSpec key).mp member).2)
  have truthDefined : ℒₒᵣ-predicate (fun key : V => s.relationFamily base testers (π₁ key) (π₂ key)) := by
    let := s.relationFamily_definable defined
    definability
  obtain ⟨table,tableSpec⟩ := OpenTuring.ArithmeticModel.finite_comprehension truthDefined keys
  refine ⟨testers,table,good,?_,?_⟩
  · intro key member left right
    exact resolved key ((requestsSpec key).mpr ⟨member,left,right⟩)
  · intro key member
    simpa only [member,true_and] using tableSpec key

end OpenTuring.Calculus.Applicative.InternalSplitting.NumericalSignature
