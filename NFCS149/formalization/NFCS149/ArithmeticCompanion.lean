module
public import NFCS149.ArithmeticSentence
public import NFCS149.InternalRefutationCalibration
public import OpenTuring.Theory.NF.ArithmeticInterpretation.Cantorian

/-! The effective NF+CS arithmetic companion for the displayed machine
sentence. These bridges use the library's actual pure-NF arithmetic
interpretation, finite NF presentation, and internal WK40 transport. No
WK40-to-machine implication is assumed here. -/
@[expose] public section
namespace NFCS149.ArithmeticCompanion
open _root_.FirstOrder _root_.FirstOrder.Language
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Arithmetic.NativePA OpenTuring.ClassicalProof.Arithmetic
open OpenTuring.Calculus.Applicative

noncomputable abbrev theory : ArithmeticTheory :=
  OpenTuring.Theory.NF.ArithmeticInterpretation.Cantorian.theory

def sentence : ArithmeticSentence := ofBoundedSentence arithmeticHalting

theorem consistent (h : OpenTuring.Theory.NF.withCS.Consistent) :
    FFL.Entailment.Consistent theory :=
  OpenTuring.Theory.NF.ArithmeticInterpretation.Cantorian.consistent h

theorem extends_pa : 𝗣𝗔 ⪯ theory :=
  OpenTuring.Theory.NF.ArithmeticInterpretation.Cantorian.extends_pa

theorem absorbs_halting
    (proof : OpenTuring.Theory.NF.withCS.Derives haltingSentence.formula) : theory ⊢ sentence :=
  OpenTuring.Theory.NF.ArithmeticInterpretation.Cantorian.absorb proof

theorem absorbs_nonhalting
    (proof : OpenTuring.Theory.NF.withCS.Derives
      (OpenTuring.Logic.Membership.Neg haltingSentence.formula)) : theory ⊢ ∼sentence :=
  OpenTuring.Theory.NF.ArithmeticInterpretation.Cantorian.absorb_neg proof

attribute [local instance] OpenTuring.Arithmetic.NativePA.arithmeticStructure
variable {V : Type} [ORingStructure V]

theorem sentence_eval :
    V↓[ℒₒᵣ] ⊧ sentence ↔ PAM V ⊨ OpenTuring.Arithmetic.Model.BinaryHistory.sigma1Halts machine :=
  ofBoundedSentence_eval arithmeticHalting

variable [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance : PAModel V := OpenTuring.Arithmetic.NativePA.model

theorem internal_refutation_to_wk
    (proof : Bootstrapping.Provable theory (^⊥ : V)) :
    Bootstrapping.Provable OpenTuring.Theory.NF.FiniteAxioms.theory (^⊥ : V) :=
  OpenTuring.Theory.NF.ArithmeticInterpretation.Cantorian.internal_refutation_to_finite proof

theorem sentence_of_core_refutation
    (proof : Bootstrapping.Provable FirstOrder.coreTheory (^⊥ : V)) : V↓[ℒₒᵣ] ⊧ sentence :=
  sentence_eval.mpr (NFCS149.internal_halting_of_core_refutation proof)

theorem sentence_of_readback_refutation
    (proof : Bootstrapping.Provable FirstOrder.readbackTheory (^⊥ : V)) : V↓[ℒₒᵣ] ⊧ sentence :=
  sentence_eval.mpr (NFCS149.internal_halting_of_readback_refutation proof)

end NFCS149.ArithmeticCompanion
