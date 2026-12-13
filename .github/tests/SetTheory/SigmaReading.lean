module
import OpenTuring.SetTheory.Arithmetic.SigmaReading
import Foundation.FirstOrder.Arithmetic.Definability.Hierarchy


open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Logic.FirstOrder OpenTuring.OmegaInterpretation

private def sentence : 𝚺ᴬ₁.Sentence := .mkSigma “∃ t, ∀ x < t, x < t”

example : (compileSigma sentence.val sentence.sigma_prop).bound 0 :=
  (compileSigma_correct _ sentence.sigma_prop).1

example {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (env : Nat → arithmeticTranslation.Model V) :
    (compileSigma sentence.val sentence.sigma_prop).internalEval
      (fun (x y : V) => x ∈ y) (fun i => (env i).val) ↔
      sentence.val.Evalb (![] : Fin 0 → arithmeticTranslation.Model V) := by
  have assignments : (fun i : Fin 0 => env i.val) = ![] := funext fun i => i.elim0
  rw [← assignments]
  exact compileSigma_internal_eval _ sentence.sigma_prop env

#print axioms OpenTuring.Logic.FirstOrder.compileSigma_correct
#print axioms OpenTuring.OmegaInterpretation.compileSigma_internal_eval
