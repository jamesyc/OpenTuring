module

public import ZF171.Logic.FFLOmega
public import OpenTuring.Calculus.SevenHead.Internal.TraceRules

/-! The statement of the verifier comparison in ordinary PA and its
interpretation in the natural numbers of every ZF model.
`ZF171.Calibration.Independence` proves the comparison. -/
@[expose] public section
namespace ZF171.Logic.CraigCalibration
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Halting OpenTuring.OmegaInterpretation

/-- Close ZF180's unary `D` predicate at its actual falsity code. -/
def oldRefutation : ArithmeticSentence := “!(D.val) 1”

@[simp] theorem oldRefutation_eval (A : Type) [ORingStructure A] :
    A↓[ℒₒᵣ] ⊧ oldRefutation ↔ D.val.Evalb ![(1 : A)] := by
  simp [oldRefutation, models_iff, Semiformula.Realize, Semiformula.Evalb, Semiformula.eval_substs]

/-- One PA implication between two closed, explicitly defined predicates. -/
def CheckerComparison : Prop := 𝗣𝗔 ⊢ oldRefutation 🡒 ZF171.FFLArithmetic.refutation

theorem internalHalts_of_comparison (compile : CheckerComparison)
    (V : Type) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (h : D.val.Evalb ![(1 : arithmeticTranslation.Model V)]) : RunSemantics.InternalHalts (fun x y : V => x ∈ y) := by
  let A := arithmeticTranslation.Model V
  have hp := models_of_provable (inferInstance : A↓[ℒₒᵣ] ⊧* 𝗣𝗔) compile
  have hh := (oldRefutation_eval A).mpr h
  apply internalHalts_of_ffl_refutation V
  simpa only [models_iff] using ((show A↓[ℒₒᵣ] ⊧ oldRefutation → A↓[ℒₒᵣ] ⊧ ZF171.FFLArithmetic.refutation from by
    simpa [models_iff] using hp) hh)

end ZF171.Logic.CraigCalibration
