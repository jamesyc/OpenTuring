module

public import ZF171.Logic.ORearCalibration
public import OpenTuring.Logic.Membership.SigmaReading
public import ZF171.Logic.CheckerComparison
public import OpenTuring.Theory.ZF.Independence.CraigRefutation

open OpenTuring.Logic.Membership

/-! ZF180's concrete Craig-padded arithmetic theory applied directly to the
membership-language sentence H171. The interface compares the two checkers on
all ZF-model naturals, permitting nonstandard proof and runtime codes. -/

@[expose] public section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
namespace ZF171.Logic.CraigCalibration

open OpenTuring.Theory.ZF
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory FFL.Entailment
open OpenTuring.Halting OpenTuring.OmegaInterpretation
open OpenTuring.Logic.FirstOrder (sigmaReading)

/-- The machine-specific comparison, evaluated on models of ZF's
own arithmetic. D is the checker predicate with the old falsity code 1. -/
def OldRefutationHalts : Prop :=
  ∀ (V : Type) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙],
    D.val.Evalb ![(1 : arithmeticTranslation.Model V)] →
    RunSemantics.InternalHalts (fun x y : V => x ∈ y)

/-- Specialize the checker implication to the literal machine’s halting sentence. -/
theorem negative_of_old_refutation (compile : OldRefutationHalts) (hc : OpenTuring.Theory.ZF.Consistent) :
    ¬ OpenTuring.Theory.ZF.Provable (OpenTuring.Logic.Membership.Neg H171) :=
  unprovable_neg_of_checker_implication (H := H171)
    (fun V _ _ _ s h => (haltFormula_eval _ s).mpr (compile V h)) hc

/-- The concrete arithmetic theory supplies the negative direction; the positive
direction follows from the ordinary standard-set semantics of the literal run. -/
theorem independence_of_old_refutation (compile : OldRefutationHalts) : IndependenceGoal :=
  ⟨negative_of_old_refutation compile,
    fun hs => ⟨positive_unprovable, negative_of_old_refutation compile (sigmaReading.consistent_of_soundness _ hs)⟩⟩

/-- Object-language PA comparison of the two explicit verifier predicates suffices
for two-way independence of the literal machine in the source proof system. -/
theorem independence_of_checker_comparison (compile : CheckerComparison) : IndependenceGoal :=
  independence_of_old_refutation (internalHalts_of_comparison compile)

end ZF171.Logic.CraigCalibration
