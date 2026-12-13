module
import OpenTuring.Calculus.ArithmeticProofBooks

open OpenTuring.Calculus.ArithmeticProofBooks
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

-- Each line either asserts zero or repeats an earlier line.
private def line (book i : M) : Prop :=
  book.[i] = 0 ∨ ∃ j < i, book.[i] = book.[j]

example {goal : M} (proof : Proves line goal) : goal = 0 := by
  have defined : 𝚺ᴬ_[3]-Predicate (fun x : M => x = 0) := by definability
  apply of_proves defined _ proof
  intro book i checked earlier
  rcases checked with zero | ⟨j, prior, repeats⟩
  · exact zero
  · exact repeats.trans (earlier j prior)

example : 𝗣𝗔 ⊢ (atNumeral (.mkSigma “x. x = 3”) 3).val 🡘
    (atNumeral (.mkSigma “x. x = x”) 3).val := by
  apply pa_iff
  intro M _ _
  simp

#print axioms OpenTuring.Calculus.ArithmeticProofBooks.of_proves
#print axioms OpenTuring.Calculus.ArithmeticProofBooks.lift_standard
#print axioms OpenTuring.Calculus.ArithmeticProofBooks.pa_iff
