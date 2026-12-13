module
import OpenTuring.SetTheory.Forcing.Extension

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory OpenTuring.SetTheory.Forcing
open OpenTuring.OmegaInterpretation

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] {Q order one : V}
variable (trans : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, Refines order a b → Refines order b c → Refines order a c)
variable (G : GroundGeneric Q (Refines order)) (refl : ∀ p ∈ Q, Refines order p p)
variable (topIn : one ∈ Q) (top : ∀ p ∈ Q, Refines order p one)

example (σ : ArithmeticSentence) :
    V↓[ℒₛₑₜ] ⊧ arithmeticTranslation.translate σ ↔
      (GenericExtension trans G refl)↓[ℒₛₑₜ] ⊧ arithmeticTranslation.translate σ :=
  check_arithmetic_iff trans G refl topIn top σ
