module
public import OpenTuring.Logic.Refutation
@[expose] public section

namespace OpenTuring.Logic

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment

/-- Transfer through a selected arithmetic reading in the source. The Δ₁
presentation is explicit instance data. The claim concerns just one sentence. -/
structure ArithmeticCalibration {L : Language} (source : Theory L)
    (read : ArithmeticSentence → FFL.FirstOrder.Sentence L) (T : ArithmeticTheory) [T.Δ₁]
    (claim : FFL.FirstOrder.Sentence L) : Prop where
  base : 𝗜𝚺₁ ⪯ T
  consistent : Consistent source → Consistent T
  internal : source ⊢ ∼claim 🡒 read T.standardProvability.con
  absorb : ∀ p, source ⊢ read p → T ⊢ p

theorem ArithmeticCalibration.neg_unprovable {L : Language} {source : Theory L}
    {read : ArithmeticSentence → FFL.FirstOrder.Sentence L} {T : ArithmeticTheory} [T.Δ₁]
    {claim : FFL.FirstOrder.Sentence L} (h : ArithmeticCalibration source read T claim)
    (consistent : Consistent source) : ¬source ⊢ ∼claim := by
  have : 𝗜𝚺₁ ⪯ T := h.base
  have : Consistent T := h.consistent consistent
  exact unprovable_of_consistency_transfer T (fun proof => h.absorb _ (h.internal ⨀ proof))

end OpenTuring.Logic
