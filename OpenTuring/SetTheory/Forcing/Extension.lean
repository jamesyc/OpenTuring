module
public import OpenTuring.SetTheory.Forcing.QuotientModel
public import OpenTuring.SetTheory.Omega.EndEmbedding
public import OpenTuring.SetTheory.Forcing.Model

public section
namespace OpenTuring.SetTheory.Forcing
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Formula)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {Q order one : V}
variable (trans : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, Refines order a b → Refines order b c → Refines order a c)
variable (G : GroundGeneric Q (Refines order)) (refl : ∀ p ∈ Q, Refines order p p)

/-- The quotient of the names by generic equality is a ZF extension of
the ground, also when the ground's membership is externally ill-founded. -/
theorem generic_extension_zf (topIn : one ∈ Q) (top : ∀ p ∈ Q, Refines order p one) :
    (GenericExtension trans G refl)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := by
  let N := genericNameModel trans G refl
  have ext := generic_extension_extensional trans G refl
  apply N.models_zf ext refl trans
  · intro p hp q hq qp a b h
    exact nameLanguage.monotone trans (name_language_monotone trans) (.mem 0 1 : Formula 2) ![a,b] hp hq qp h
  · exact (checkEmbedding trans G refl topIn top).models_infinity ext

/-- With a greatest condition, the extension has exactly the same arithmetic
sentences as its ground, including for nonstandard ground models. -/
theorem check_arithmetic_iff (topIn : one ∈ Q) (top : ∀ p ∈ Q, Refines order p one)
    (φ : ArithmeticSentence) :
    V↓[ℒₛₑₜ] ⊧ OpenTuring.OmegaInterpretation.arithmeticTranslation.translate φ ↔
      (GenericExtension trans G refl)↓[ℒₛₑₜ] ⊧ OpenTuring.OmegaInterpretation.arithmeticTranslation.translate φ := by
  letI := generic_extension_zf trans G refl topIn top
  exact (checkEmbedding trans G refl topIn top).arithmetic_iff φ

end OpenTuring.SetTheory.Forcing
