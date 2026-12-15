module
public import NFCS149.Machine
public import OpenTuring.Arithmetic.Model.BinaryHistory
public import OpenTuring.Arithmetic.Model.BinaryHistory.Complexity
public import OpenTuring.ClassicalProof.Arithmetic.TranslationScope
public import OpenTuring.Theory.NF.PABackend
public import OpenTuring.Theory.NF.ArithmeticReading

/-! One fixed arithmetic sentence for the literal blank-start machine.
The library constructs its finite transition formula directly from the table.
The standard interpretation and its internal reading in every constructed NF
arithmetic model are kept distinct. -/
@[expose] public section
namespace NFCS149
open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.Arithmetic.Model
open OpenTuring.ClassicalProof OpenTuring.ClassicalProof.Arithmetic
open OpenTuring.ClassicalProof.Arithmetic.Translation

def arithmeticHalting : L_arith.Sentence := BinaryHistory.sigma1Halts machine

theorem arithmeticHalting_isSigmaOne : IsSigmaOne arithmeticHalting :=
  BinaryHistory.sigma1Halts_isSigmaOne machine

theorem arithmeticHalting_standard : (Nat ⊨ arithmeticHalting) ↔ machine.Halts :=
  BinaryHistory.nat_models_sigma1Halts_iff machine

def namedHalting : PAFormula := bfToPA arithmeticHalting

theorem namedHalting_closed (i : Nat) : namedHalting.hasFree i = false :=
  sentenceToPA_closed arithmeticHalting i

/-- The fixed membership-language halting sentence. Its finite-cardinal
interpretation is supplied by pure NF and does not depend on a chosen model. -/
def haltingSentence : OpenTuring.Logic.Membership.Sentence :=
  OpenTuring.Theory.NF.arithmeticSentence arithmeticHalting

/-- The arithmetic sentence ranges over the NF model's own internal natural
numbers and its own encoded histories. No standard-time restriction is made. -/
theorem arithmeticHalting_in_nf {V : Type} {E : V → V → Prop}
    (model : OpenTuring.Theory.NF.SetModel E)
    (natural : OpenTuring.Theory.NF.NaturalSystem E) :
    letI := natural.paStructure model
    (PAM natural.Carrier ⊨ arithmeticHalting) ↔
      ∃ k a b : PAM natural.Carrier,
        BinaryHistory.IsHaltingHistoryA (PAM natural.Carrier) machine k a b := by
  let := natural.paStructure model
  exact BinaryHistory.realize_sigma1Halts (natural.bounded_paModel model) machine

/-- Every NF model reads the displayed membership sentence as the existence
of one of its own arithmetic computation histories for the literal machine. -/
theorem haltingSentence_in_nf {V : Type} {E : V → V → Prop}
    (model : OpenTuring.Theory.NF.SetModel E) (env : Nat → V) :
    letI := model.canonicalNaturals.paStructure model
    OpenTuring.Logic.Membership.eval E haltingSentence.formula env ↔
      ∃ k a b : PAM model.canonicalNaturals.Carrier,
        BinaryHistory.IsHaltingHistoryA (PAM model.canonicalNaturals.Carrier) machine k a b := by
  let := model.canonicalNaturals.paStructure model
  exact (OpenTuring.Theory.NF.arithmeticSentence_eval model arithmeticHalting env).trans
    (arithmeticHalting_in_nf model model.canonicalNaturals)

end NFCS149
