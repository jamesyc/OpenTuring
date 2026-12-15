module
public import OpenTuring.Theory.NFU.Foundation.FixedArithmetic
public import OpenTuring.Arithmetic.Interpretation.DirectReading
public import OpenTuring.SetTheory.Omega.Reading

/-! The fixed source arithmetic reads exactly the existing omega model in
the fixed graph-type universe. This connects the source numeral graphs to
the carrier used by the partition and bounded-satisfaction formulas. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.Foundation
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder OpenTuring.OmegaInterpretation

def fixedNumeralInterpretation : OpenTuring.Arithmetic.Interpretation.Interp language :=
  OpenTuring.Arithmetic.Interpretation.ofDirect fixedArithmetic.toTemplates

variable {V : Type} [Nonempty V] [ambient : Tarski.Structure language V]
variable [Tarski.Structure.Eq language V]
variable (model : NFU.SetModel (setPredicate ambient) (membership ambient))
variable (cs : OpenTuring.SetTheory.Cantorian.Axiom (membership ambient))
variable (infinity : OpenTuring.SetTheory.Membership.AdjunctionInfinity (membership ambient))

noncomputable def fixedArithmeticReading :
    letI : model.FixedPoint↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := model.fixed_foundationZF cs infinity
    fixedArithmetic.toTemplates.ModelReading V
      (arithmeticTranslation.Model model.FixedPoint) := by
  let : V↓[language] ⊧* withInfinityCS := models_withInfinityCS_iff.mpr ⟨model,infinity,cs⟩
  let : model.FixedPoint↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := model.fixed_foundationZF cs infinity
  exact fixedZFInterpretation.composeReading arithmeticTranslation
    (fixedReading model) arithmeticReading

theorem fixedArithmeticReading_embed :
    letI : model.FixedPoint↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := model.fixed_foundationZF cs infinity
    ∀ n : arithmeticTranslation.Model model.FixedPoint,
      (fixedArithmeticReading model cs infinity).embed n = n.val.val := by
  intro n
  rfl

end OpenTuring.Theory.NFU.Foundation
