module
public import OpenTuring.FirstOrder.FiniteTheoryCoding
public import OpenTuring.FirstOrder.ClosedQuotation
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.Basic

/-! A fixed literal theory list supplies an actual internally finite closed
sequent containing the negation of every internally recognized axiom. -/
@[expose] public section
namespace OpenTuring.FirstOrder.FiniteTheoryCoding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {L : Language} [L.Encodable] [L.LORDefinable]

noncomputable def negativeContext : List (Sentence L) → V
  | [] => ∅
  | p :: ps => insert (neg L (⌜p⌝ : V)) (negativeContext ps)

theorem mem_negativeContext (sentences : List (Sentence L)) (p : V) :
    p ∈ (negativeContext sentences : V) ↔ ∃ q ∈ sentences, p = neg L (⌜q⌝ : V) := by
  induction sentences with
  | nil => simp [negativeContext]
  | cons q qs ih => simp [negativeContext,ih]

theorem negativeContext_formed (sentences : List (Sentence L)) :
    IsFormulaSet L (negativeContext sentences : V) := by
  intro p member
  obtain ⟨q,_,rfl⟩ := (mem_negativeContext sentences p).mp member
  exact (Sentence.quote_isSemiformula₀ q).neg

theorem closed_quote (p : Sentence L) : shift L (⌜p⌝ : V) = ⌜p⌝ := by
  rw [Sentence.quote_def,← FFL.FirstOrder.Semiformula.quote_shift]
  simp

theorem negativeContext_closed (sentences : List (Sentence L)) :
    setShift L (negativeContext sentences : V) = negativeContext sentences := by
  induction sentences with
  | nil => simp [negativeContext]
  | cons p ps ih =>
    simp [negativeContext,shift_neg (Sentence.quote_isSemiformula₀ p),closed_quote,ih]

theorem negativeContext_covers (sentences : List (Sentence L)) :
    letI : Theory.Δ₁ ({q | q ∈ sentences} : Theory L) := Theory.Δ₁.ofList sentences
    ∀ p ∈ Theory.Δ₁Class ({q | q ∈ sentences} : Theory L) (V := V),
      neg L p ∈ (negativeContext sentences : V) := by
  let : Theory.Δ₁ ({q | q ∈ sentences} : Theory L) := Theory.Δ₁.ofList sentences
  intro p member
  obtain ⟨q,mem,rfl⟩ := (mem_class_iff sentences p).mp member
  exact (mem_negativeContext sentences _).mpr ⟨q,mem,rfl⟩

end OpenTuring.FirstOrder.FiniteTheoryCoding
