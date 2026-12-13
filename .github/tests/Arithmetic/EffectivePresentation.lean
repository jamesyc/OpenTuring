module
import OpenTuring.Arithmetic.Presentation.Effective

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open OpenTuring.Arithmetic

example {T : ArithmeticTheory} (first second : EffectivePresentation T) (p : ArithmeticSentence) :
    first.padded ⊢ p ↔ second.padded ⊢ p :=
  first.derives_iff second p

example {L : Language} [L.Encodable] [L.LORDefinable] {T : Theory L}
    (first second : EffectivePresentation T) (p : FFL.FirstOrder.Sentence L) :
    first.padded ⊢ p ↔ second.padded ⊢ p :=
  first.derives_iff second p

example {L : Language} [L.Encodable] [L.LORDefinable] {T : Theory L}
    (presentation : EffectivePresentation T) (p : FFL.FirstOrder.Sentence L) :
    presentation.padded ⊢ p ↔ T ⊢ p :=
  presentation.padded_derives_iff p

example (T : ArithmeticTheory) [T.Δ₁] (p : ArithmeticSentence) :
    (EffectivePresentation.ofDeltaOne T).padded ⊢ p ↔ T ⊢ p :=
  (EffectivePresentation.ofDeltaOne T).padded_derives_iff p
