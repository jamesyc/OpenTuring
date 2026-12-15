module
public import OpenTuring.Theory.NF.ArithmeticReading
public import OpenTuring.Arithmetic.Model.SigmaOne
public import OpenTuring.Logic.Membership.Deduction

/-! Arithmetic soundness for the concrete pure-NF interpretation. The
hypothesis refers to a syntactic class and to standard arithmetic truth; it
does not assume the truth or unprovability of any particular machine sentence.
It may be used with NF itself or with any extension of NF. -/
@[expose] public section
namespace OpenTuring.Theory.NF
open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.Logic.Membership
open OpenTuring.Arithmetic.Model

/-- Standard Σ₁ soundness for the fixed finite-cardinal reading. -/
def SigmaOneSound (T : OpenTuring.Logic.Membership.Theory) : Prop :=
  ∀ p : L_arith.Sentence, IsSigmaOne p →
    T.Derives (arithmeticSentence p).formula → Nat ⊨ p

namespace SigmaOneSound
variable {T U : OpenTuring.Logic.Membership.Theory}

theorem consistent (sound : SigmaOneSound T) : T.Consistent := by
  intro refutes
  have impossible := sound (⊥ : L_arith.Sentence) .bot refutes.explode
  exact impossible

theorem mono (sound : SigmaOneSound T) (included : ∀ p, U p → T p) : SigmaOneSound U :=
  fun p sigma proof => sound p sigma (proof.mono included)

theorem not_derives_of_false (sound : SigmaOneSound T) {p : L_arith.Sentence}
    (sigma : IsSigmaOne p) (falseInNat : ¬Nat ⊨ p) :
    ¬T.Derives (arithmeticSentence p).formula :=
  fun proof => falseInNat (sound p sigma proof)

theorem consistent_adjoin_neg_of_false (sound : SigmaOneSound T) {p : L_arith.Sentence}
    (sigma : IsSigmaOne p) (falseInNat : ¬Nat ⊨ p) :
    OpenTuring.Logic.Membership.Theory.Consistent
      (OpenTuring.Logic.AxiomSet.adjoin T (Neg (arithmeticSentence p).formula)) := by
  apply OpenTuring.Logic.Membership.Theory.consistent_adjoin_iff_not_derives_neg.mpr
  intro proof
  exact sound.not_derives_of_false sigma falseInNat proof.neg_elim

end SigmaOneSound
end OpenTuring.Theory.NF
