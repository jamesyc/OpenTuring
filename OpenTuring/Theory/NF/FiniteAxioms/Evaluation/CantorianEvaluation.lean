module
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CantorianWitnessClauses
import Mathlib.Tactic.FinCases

/-! Exact optional-operation evaluation in a six-stage window. All
failure selectors see one identical relation context, so their components
retain the coherence proved for the concrete selector family. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Supported
open OpenTuring.SetTheory.Supported.Tower OpenTuring.SetTheory.Recursion
open OpenTuring.OmegaInterpretation (arithmeticTranslation)
open scoped FFL.FirstOrder.Arithmetic

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} {ladder : ClosedLadder order} {top : Ordinal V}
local notation "N" => arithmeticTranslation.Model V
attribute [local irreducible] arithmeticTranslation
variable {placement : V} {base : arithmeticTranslation.Model V}

theorem Window.eval_cantorian_at (window : Window top placement base) (tag : Fin 10)
    (first second : N) (index firstIndex secondIndex : Fin 6)
    (firstShift : (firstIndex.val : Int) = (index.val : Int)+InternalEvaluation.firstOffsets ⟨tag.val+22,by omega⟩)
    (secondShift : (secondIndex.val : Int) = (index.val : Int)+InternalEvaluation.secondOffsets ⟨tag.val+22,by omega⟩) :
    evalAt ladder top placement base (Numerical.binaryValue ⟨tag.val+22,by omega⟩ first second) index.val =
      CantorianSelectors.guarded ladder top tag (contextAt placement base index.val
        (evalAt ladder top placement base first firstIndex.val) (evalAt ladder top placement base second secondIndex.val)) := by
  rw [window.eval_operation ⟨tag.val+22,by omega⟩ first second index,SupportedAlgebra.operation_cantorian,
    show (position base index.val).val = (base+(index.val : N)).val from rfl,
    NaturalOffsets.shift_fixed_of_int base index.val firstIndex.val _ firstShift,
    NaturalOffsets.shift_fixed_of_int base index.val secondIndex.val _ secondShift]
  rfl

theorem Window.eval_failure (window : Window top placement base) (tag : Fin 6) (first second : N) :
    evalAt ladder top placement base (Numerical.binaryValue ⟨tag.val+26,by omega⟩ first second) 1 =
      CantorianSelectors.guarded ladder top ⟨tag.val+4,by omega⟩ (contextAt placement base 1
        (evalAt ladder top placement base first 4) (evalAt ladder top placement base second 4)) := by
  exact window.eval_cantorian_at ⟨tag.val+4,by omega⟩ first second 1 4 4
    (by fin_cases tag <;> decide) (by fin_cases tag <;> decide)

/-- Convert a syntax flag to its wire in the Cantorian evaluator's operation block. -/
theorem flag_wire (tag : Fin 3) :
    OperationTag.flag tag = ⟨(CantorianSelectors.flagIndex tag).val + 22, by omega⟩ :=
  Fin.ext (Nat.add_comm 23 tag.val)

theorem Window.eval_flag (window : Window top placement base) (tag : Fin 3) (first second : N) :
    evalAt ladder top placement base (Numerical.binaryValue (OperationTag.flag tag) first second) 5 =
      CantorianSelectors.guarded ladder top (CantorianSelectors.flagIndex tag) (contextAt placement base 5
        (evalAt ladder top placement base first 4) (evalAt ladder top placement base second 4)) := by
  rw [flag_wire]
  exact window.eval_cantorian_at (CantorianSelectors.flagIndex tag) first second 5 4 4
    (by fin_cases tag <;> decide) (by fin_cases tag <;> decide)

theorem Window.eval_mixed (window : Window top placement base) (first second : N) :
    evalAt ladder top placement base (Numerical.binaryValue 22 first second) 4 =
      CantorianSelectors.guarded ladder top 0 (contextAt placement base 4
        (evalAt ladder top placement base first 2) (evalAt ladder top placement base second 2)) :=
  window.eval_cantorian_at 0 first second 4 2 2 (by decide) (by decide)

theorem Window.flag_failure_stages (window : Window top placement base) (first second : V) :
    ∀ i, CantorianSelectors.Context.flagLevels i (contextAt placement base 5 first second) =
      CantorianSelectors.Context.failureLevels i (contextAt placement base 1 first second) := by
  intro i
  unfold CantorianSelectors.Context.flagLevels CantorianSelectors.Context.failureLevels
  exact (window.context_level 5 ⟨i.val+1,by omega⟩ ⟨i.val+1,by omega⟩
    (by change 5+(i.val+1) = (i.val+1)+5; omega) first second).trans
    (window.context_level 1 ⟨i.val+1,by omega⟩ ⟨i.val+5,by omega⟩
      (by change 1+(i.val+5) = (i.val+1)+5; omega) first second).symm

end OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow
