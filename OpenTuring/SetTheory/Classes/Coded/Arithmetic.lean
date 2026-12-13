module
public import OpenTuring.SetTheory.Classes.RelativeConstructibleModel
public import OpenTuring.SetTheory.Omega.TransitiveSubtype

public section

open OpenTuring.SetTheory.Classes (RelativeConstructible class_mem)

open OpenTuring.SetTheory.Coding.FormulaWords

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (ConstructiblePoint)

namespace OpenTuring.SetTheory.RelativeHierarchy
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.OmegaInterpretation (arithmeticTranslation)
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {X : V} [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem arithmetic_iff (φ : ArithmeticSentence) :
    (ConstructiblePoint X)↓[ℒₛₑₜ] ⊧ arithmeticTranslation.translate φ ↔
      V↓[ℒₛₑₜ] ⊧ arithmeticTranslation.translate φ :=
  OpenTuring.OmegaInterpretation.subtype_arithmetic_iff (P := RelativeConstructible X)
    (fun {_ _} ha hb => class_mem ha hb) (fun _ _ => Iff.rfl) φ

end OpenTuring.SetTheory.RelativeHierarchy
