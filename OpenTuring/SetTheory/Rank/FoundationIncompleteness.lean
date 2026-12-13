module
public import OpenTuring.SetTheory.Rank.FoundationRankChoice
public import OpenTuring.SetTheory.Omega.ProofTransport
public import Foundation.FirstOrder.Incompleteness.StandardProvability

/-! Gödel's second incompleteness theorem for an effective arithmetic
companion of the rank-choice theory. -/
@[expose] public section

namespace OpenTuring.SetTheory.Rank

open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.SetTheory FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open OpenTuring.OmegaInterpretation

/-- A calibrated arithmetic sentence cannot be refuted by the rank-choice
theory when its effective companion is consistent. -/
theorem rankChoice_nonhalting_unprovable {A : ArithmeticTheory} [A.Δ₁] [𝗣𝗔 ⪯ A]
    (consistent : Consistent A) {halting : ArithmeticSentence}
    (proofTransport : ∀ φ, rankChoiceTheory ⊢ arithmeticTranslation.translate φ → A ⊢ φ)
    (calibration : 𝗣𝗔 ⊢ (∼halting) 🡒 A.standardProvability.con) :
    rankChoiceTheory ⊬ ∼arithmeticTranslation.translate halting := by
  let : 𝗜𝚺₁ ⪯ A := WeakerThan.trans (inferInstance : 𝗜𝚺₁ ⪯ 𝗣𝗔) inferInstance
  let : 𝗣𝗔⁻ ⪯ A := WeakerThan.trans (inferInstance : 𝗣𝗔⁻ ⪯ 𝗜𝚺₁) inferInstance
  let : Consistent A := consistent
  intro refutation
  have translation : arithmeticTranslation.translate (∼halting) = ∼arithmeticTranslation.translate halting :=
    (arithmeticTranslation.translate : ArithmeticSentence →ˡᶜ SetTheorySentence).map_neg' _
  have arith := proofTransport _ (translation.symm ▸ refutation)
  exact ProvabilityAbstraction.con_unprovable (𝔅 := A.standardProvability)
    (WeakerThan.pbl calibration ⨀ arith)

end OpenTuring.SetTheory.Rank
