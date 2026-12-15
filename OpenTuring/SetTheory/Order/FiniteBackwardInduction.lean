module
public import Foundation.FirstOrder.SetTheory.ZF.ZF

/-! Backwards induction on an internally finite initial segment. The
predicate is first-order definable, so the result also applies when the
terminal natural number is nonstandard externally. -/
@[expose] public section
namespace OpenTuring.SetTheory.Order
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem finite_backward_induction {P : V → Prop} (defined : ℒₛₑₜ-predicate[V] P)
    {last : V} (natural : last ∈ (ω : V)) (terminal : P last)
    (previous : ∀ i ∈ last, P (succ i) → P i) : ∀ i ∈ succ last, P i := by
  let _ := defined
  have all : ∀ n ∈ (ω : V), P n → (∀ i ∈ n, P (succ i) → P i) → ∀ i ∈ succ n, P i := by
    apply naturalNumber_induction
    · definability
    · intro atZero _ i inside
      rcases mem_succ_iff.mp inside with rfl | impossible
      · exact atZero
      · exact (not_mem_empty (by simpa only [zero_def] using impossible)).elim
    · intro n _ induction atNext step i inside
      rcases mem_succ_iff.mp inside with rfl | before
      · exact atNext
      · exact induction (step n (mem_succ_self n) atNext)
          (fun j member => step j (mem_succ_iff.mpr (.inr member))) i before
  exact all last natural terminal previous

end OpenTuring.SetTheory.Order
