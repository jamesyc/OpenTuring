module
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Theory

/-! Exact meaning of the existing literal-list axiom recognizer in every
arithmetic model. Even a nonstandard recognized code is one of the fixed
standard sentence codes. This does not apply to arbitrary Δ₁ recognizers. -/
@[expose] public section
namespace OpenTuring.FirstOrder.FiniteTheoryCoding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type u} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {L : Language} [L.Encodable] [L.LORDefinable]

theorem mem_class_iff (sentences : List (Sentence L)) (p : V) :
    letI : Theory.Δ₁ ({q | q ∈ sentences} : Theory L) := Theory.Δ₁.ofList sentences
    p ∈ Theory.Δ₁Class ({q | q ∈ sentences} : Theory L) ↔
      ∃ q ∈ sentences, p = (⌜q⌝ : V) := by
  induction sentences with
  | nil =>
    change (V ⊧/![p] (⊥ : ArithmeticSemisentence 1)) ↔ ∃ q ∈ ([] : List (Sentence L)), p = (⌜q⌝ : V)
    simp
  | cons q qs ih =>
    change (V ⊧/![p] ((Theory.Δ₁.singleton q).ch ⋎ (Theory.Δ₁.ofList qs).ch).val) ↔ _
    have previous : (V ⊧/![p] (Theory.Δ₁.ofList qs).ch.val) ↔ ∃ r ∈ qs, p = (⌜r⌝ : V) := ih
    simp only [Bounding.HierarchySymbol.Semiformula.val_or,LogicalConnective.HomClass.map_or,
      LogicalConnective.Prop.or_eq]
    rw [previous]
    simp [Sentence.quote_eq_encode,numeral_eq_natCast]

end OpenTuring.FirstOrder.FiniteTheoryCoding
