module
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CoreEvaluation
import Mathlib.Tactic.FinCases

/-! Concrete selector evaluation equations on the fixed finite sorts used
by the pure-membership clauses. Each equation follows from the actual
internal evaluator and the named selector readback. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Supported
open OpenTuring.SetTheory.Supported.Tower
open OpenTuring.SetTheory.Supported.Tower.TypedOperations
open OpenTuring.SetTheory.Supported.Tower.TypedRelations
open OpenTuring.OmegaInterpretation (arithmeticTranslation)
open scoped FFL.FirstOrder.Arithmetic

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} {ladder : ClosedLadder order} {top : Ordinal V}
local notation "N" => arithmeticTranslation.Model V
attribute [local irreducible] arithmeticTranslation
variable {placement : V} {base : arithmeticTranslation.Model V}

theorem Window.eval_singletonLift (window : Window top placement base) (first second : N) :
    evalAt ladder top placement base (Numerical.binaryValue 4 first second) 4 =
      singletonLiftObject ladder top (prefixLevels (levels placement base) (by decide : 3 ≤ 4)) (evalAt ladder top placement base first 3) := by
  have readback := window.eval_raw_at (ladder := ladder) 4 (by decide) first second 4 3 4 (by rfl) (by rfl)
  change evalAt ladder top placement base (Numerical.binaryValue 4 first second) 4 =
    CoreSelectors.raw ladder top 4 (contextAt placement base 4
      (evalAt ladder top placement base first 3) (evalAt ladder top placement base second 4)) at readback
  have stages : SelectorContext.levels ![1,2,3,4,5] (contextAt placement base 4
      (evalAt ladder top placement base first 3) (evalAt ladder top placement base second 4)) = (prefixLevels (levels placement base) (by decide : 3 ≤ 4)) :=
    window.context_prefix (by decide : 3 ≤ 4) 4 ![1,2,3,4,5]
      (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide) _ _
  rw [readback,CoreSelectors.raw_singletonLift,stages]
  simp only [contextAt,SelectorContext.first_pack]

theorem Window.eval_tripleThird (window : Window top placement base) (first second : N) :
    evalAt ladder top placement base (Numerical.binaryValue 5 first second) 5 =
      tripleProjectionObject ladder top true (prefixLevels (levels placement base) (by decide : 4 ≤ 4)) (evalAt ladder top placement base first 3) := by
  have readback := window.eval_raw_at (ladder := ladder) 5 (by decide) first second 5 3 5 (by rfl) (by rfl)
  change evalAt ladder top placement base (Numerical.binaryValue 5 first second) 5 =
    CoreSelectors.raw ladder top 5 (contextAt placement base 5
      (evalAt ladder top placement base first 3) (evalAt ladder top placement base second 5)) at readback
  have stages : SelectorContext.levels ![0,1,2,3,4,5] (contextAt placement base 5
      (evalAt ladder top placement base first 3) (evalAt ladder top placement base second 5)) = (prefixLevels (levels placement base) (by decide : 4 ≤ 4)) :=
    window.context_prefix (by decide : 4 ≤ 4) 5 ![0,1,2,3,4,5]
      (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide) _ _
  rw [readback,CoreSelectors.raw_tripleThird,stages]
  simp only [contextAt,SelectorContext.first_pack]

theorem Window.eval_tripleSecond (window : Window top placement base) (first second : N) :
    evalAt ladder top placement base (Numerical.binaryValue 6 first second) 5 =
      tripleProjectionObject ladder top false (prefixLevels (levels placement base) (by decide : 4 ≤ 4)) (evalAt ladder top placement base first 3) := by
  have readback := window.eval_raw_at (ladder := ladder) 6 (by decide) first second 5 3 5 (by rfl) (by rfl)
  change evalAt ladder top placement base (Numerical.binaryValue 6 first second) 5 =
    CoreSelectors.raw ladder top 6 (contextAt placement base 5
      (evalAt ladder top placement base first 3) (evalAt ladder top placement base second 5)) at readback
  have stages : SelectorContext.levels ![0,1,2,3,4,5] (contextAt placement base 5
      (evalAt ladder top placement base first 3) (evalAt ladder top placement base second 5)) = (prefixLevels (levels placement base) (by decide : 4 ≤ 4)) :=
    window.context_prefix (by decide : 4 ≤ 4) 5 ![0,1,2,3,4,5]
      (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide) _ _
  rw [readback,CoreSelectors.raw_tripleSecond,stages]
  simp only [contextAt,SelectorContext.first_pack]

theorem Window.eval_verticalCylinder (window : Window top placement base) (first second : N) :
    evalAt ladder top placement base (Numerical.binaryValue 7 first second) 3 =
      verticalCylinderObject ladder top (prefixLevels (levels placement base) (by decide : 2 ≤ 4)) (evalAt ladder top placement base first 1) := by
  have readback := window.eval_raw_at (ladder := ladder) 7 (by decide) first second 3 1 3 (by rfl) (by rfl)
  change evalAt ladder top placement base (Numerical.binaryValue 7 first second) 3 =
    CoreSelectors.raw ladder top 7 (contextAt placement base 3
      (evalAt ladder top placement base first 1) (evalAt ladder top placement base second 3)) at readback
  have stages : SelectorContext.levels ![2,3,4,5] (contextAt placement base 3
      (evalAt ladder top placement base first 1) (evalAt ladder top placement base second 3)) = (prefixLevels (levels placement base) (by decide : 2 ≤ 4)) :=
    window.context_prefix (by decide : 2 ≤ 4) 3 ![2,3,4,5]
      (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide) _ _
  rw [readback,CoreSelectors.raw_verticalCylinder,stages]
  simp only [contextAt,SelectorContext.first_pack]

theorem Window.eval_universalColumn (window : Window top placement base) (first second : N) :
    evalAt ladder top placement base (Numerical.binaryValue 8 first second) 1 =
      universalColumnObject ladder top (prefixLevels (levels placement base) (by decide : 3 ≤ 4)) (evalAt ladder top placement base first 4) := by
  have readback := window.eval_raw_at (ladder := ladder) 8 (by decide) first second 1 4 1 (by rfl) (by rfl)
  change evalAt ladder top placement base (Numerical.binaryValue 8 first second) 1 =
    CoreSelectors.raw ladder top 8 (contextAt placement base 1
      (evalAt ladder top placement base first 4) (evalAt ladder top placement base second 1)) at readback
  have stages : SelectorContext.levels ![4,5,6,7,8] (contextAt placement base 1
      (evalAt ladder top placement base first 4) (evalAt ladder top placement base second 1)) = (prefixLevels (levels placement base) (by decide : 3 ≤ 4)) :=
    window.context_prefix (by decide : 3 ≤ 4) 1 ![4,5,6,7,8]
      (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide) _ _
  rw [readback,CoreSelectors.raw_universalColumn,stages]
  simp only [contextAt,SelectorContext.first_pack]

theorem Window.eval_converse (window : Window top placement base) (first second : N) :
    evalAt ladder top placement base (Numerical.binaryValue 9 first second) 3 =
      converseObject ladder top (prefixLevels (levels placement base) (by decide : 2 ≤ 4)) (evalAt ladder top placement base first 3) := by
  have readback := window.eval_raw_at (ladder := ladder) 9 (by decide) first second 3 3 3 (by rfl) (by rfl)
  change evalAt ladder top placement base (Numerical.binaryValue 9 first second) 3 =
    CoreSelectors.raw ladder top 9 (contextAt placement base 3
      (evalAt ladder top placement base first 3) (evalAt ladder top placement base second 3)) at readback
  have stages : SelectorContext.levels ![2,3,4,5] (contextAt placement base 3
      (evalAt ladder top placement base first 3) (evalAt ladder top placement base second 3)) = (prefixLevels (levels placement base) (by decide : 2 ≤ 4)) :=
    window.context_prefix (by decide : 2 ≤ 4) 3 ![2,3,4,5]
      (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide) _ _
  rw [readback,CoreSelectors.raw_converse,stages]
  simp only [contextAt,SelectorContext.first_pack]

theorem Window.eval_singletonClass (window : Window top placement base) (first second : N) :
    evalAt ladder top placement base (Numerical.binaryValue 10 first second) 2 =
      singletonClassObject ladder top (prefixLevels (levels placement base) (by decide : 1 ≤ 4)) := by
  have readback := window.eval_raw_at (ladder := ladder) 10 (by decide) first second 2 2 2 (by rfl) (by rfl)
  change evalAt ladder top placement base (Numerical.binaryValue 10 first second) 2 =
    CoreSelectors.raw ladder top 10 (contextAt placement base 2
      (evalAt ladder top placement base first 2) (evalAt ladder top placement base second 2)) at readback
  have stages : SelectorContext.levels ![3,4,5] (contextAt placement base 2
      (evalAt ladder top placement base first 2) (evalAt ladder top placement base second 2)) = (prefixLevels (levels placement base) (by decide : 1 ≤ 4)) :=
    window.context_prefix (by decide : 1 ≤ 4) 2 ![3,4,5]
      (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide) _ _
  rw [readback,CoreSelectors.raw_singletonClass,stages]

theorem Window.eval_subsetRelation (window : Window top placement base) (first second : N) :
    evalAt ladder top placement base (Numerical.binaryValue 11 first second) 4 =
      subsetRelationObject ladder top (prefixLevels (levels placement base) (by decide : 3 ≤ 4)) := by
  have readback := window.eval_raw_at (ladder := ladder) 11 (by decide) first second 4 4 4 (by rfl) (by rfl)
  change evalAt ladder top placement base (Numerical.binaryValue 11 first second) 4 =
    CoreSelectors.raw ladder top 11 (contextAt placement base 4
      (evalAt ladder top placement base first 4) (evalAt ladder top placement base second 4)) at readback
  have stages : SelectorContext.levels ![1,2,3,4,5] (contextAt placement base 4
      (evalAt ladder top placement base first 4) (evalAt ladder top placement base second 4)) = (prefixLevels (levels placement base) (by decide : 3 ≤ 4)) :=
    window.context_prefix (by decide : 3 ≤ 4) 4 ![1,2,3,4,5]
      (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide) _ _
  rw [readback,CoreSelectors.raw_subsetRelation,stages]

theorem Window.eval_difference (window : Window top placement base) (first second : N) :
    evalAt ladder top placement base (Numerical.binaryValue 12 first second) 0 =
      differenceWitness ladder top (prefixLevels (levels placement base) (by decide : 0 ≤ 4)) (evalAt ladder top placement base first 1) (evalAt ladder top placement base second 1) := by
  have readback := window.eval_raw_at (ladder := ladder) 12 (by decide) first second 0 1 1 (by rfl) (by rfl)
  change evalAt ladder top placement base (Numerical.binaryValue 12 first second) 0 =
    CoreSelectors.raw ladder top 12 (contextAt placement base 0
      (evalAt ladder top placement base first 1) (evalAt ladder top placement base second 1)) at readback
  have stages : SelectorContext.levels ![5,6] (contextAt placement base 0
      (evalAt ladder top placement base first 1) (evalAt ladder top placement base second 1)) = (prefixLevels (levels placement base) (by decide : 0 ≤ 4)) :=
    window.context_prefix (by decide : 0 ≤ 4) 0 ![5,6]
      (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide) _ _
  rw [readback,CoreSelectors.raw_difference,stages]
  simp only [contextAt,SelectorContext.first_pack,SelectorContext.second_pack]

theorem Window.eval_singletonPreimage (window : Window top placement base) (first second : N) :
    evalAt ladder top placement base (Numerical.binaryValue 15 first second) 0 =
      singletonPreimageObject ladder top (prefixLevels (levels placement base) (by decide : 0 ≤ 4)) (evalAt ladder top placement base first 1) := by
  have readback := window.eval_raw_at (ladder := ladder) 15 (by decide) first second 0 1 0 (by rfl) (by rfl)
  change evalAt ladder top placement base (Numerical.binaryValue 15 first second) 0 =
    CoreSelectors.raw ladder top 15 (contextAt placement base 0
      (evalAt ladder top placement base first 1) (evalAt ladder top placement base second 0)) at readback
  have stages : SelectorContext.levels ![5,6] (contextAt placement base 0
      (evalAt ladder top placement base first 1) (evalAt ladder top placement base second 0)) = (prefixLevels (levels placement base) (by decide : 0 ≤ 4)) :=
    window.context_prefix (by decide : 0 ≤ 4) 0 ![5,6]
      (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide) _ _
  rw [readback,CoreSelectors.raw_singletonPreimage,stages]
  simp only [contextAt,SelectorContext.first_pack]

theorem Window.eval_universalFailure (window : Window top placement base) (first second : N) :
    evalAt ladder top placement base (Numerical.binaryValue 16 first second) 1 =
      universalFailureWitness ladder top (prefixLevels (levels placement base) (by decide : 3 ≤ 4)) (evalAt ladder top placement base first 0) (evalAt ladder top placement base second 4) := by
  have readback := window.eval_raw_at (ladder := ladder) 16 (by decide) first second 1 0 4 (by rfl) (by rfl)
  change evalAt ladder top placement base (Numerical.binaryValue 16 first second) 1 =
    CoreSelectors.raw ladder top 16 (contextAt placement base 1
      (evalAt ladder top placement base first 0) (evalAt ladder top placement base second 4)) at readback
  have stages : SelectorContext.levels ![4,5,6,7,8] (contextAt placement base 1
      (evalAt ladder top placement base first 0) (evalAt ladder top placement base second 4)) = (prefixLevels (levels placement base) (by decide : 3 ≤ 4)) :=
    window.context_prefix (by decide : 3 ≤ 4) 1 ![4,5,6,7,8]
      (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide) _ _
  rw [readback,CoreSelectors.raw_universalFailure,stages]
  simp only [contextAt,SelectorContext.first_pack,SelectorContext.second_pack]

theorem Window.eval_relativeDifference (window : Window top placement base) (first second : N) :
    evalAt ladder top placement base (Numerical.binaryValue 17 first second) 0 =
      relativeDifferenceWitness ladder top (prefixLevels (levels placement base) (by decide : 0 ≤ 4)) (evalAt ladder top placement base first 1) (evalAt ladder top placement base second 1) := by
  have readback := window.eval_raw_at (ladder := ladder) 17 (by decide) first second 0 1 1 (by rfl) (by rfl)
  change evalAt ladder top placement base (Numerical.binaryValue 17 first second) 0 =
    CoreSelectors.raw ladder top 17 (contextAt placement base 0
      (evalAt ladder top placement base first 1) (evalAt ladder top placement base second 1)) at readback
  have stages : SelectorContext.levels ![5,6] (contextAt placement base 0
      (evalAt ladder top placement base first 1) (evalAt ladder top placement base second 1)) = (prefixLevels (levels placement base) (by decide : 0 ≤ 4)) :=
    window.context_prefix (by decide : 0 ≤ 4) 0 ![5,6]
      (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide) _ _
  rw [readback,CoreSelectors.raw_relativeDifference,stages]
  simp only [contextAt,SelectorContext.first_pack,SelectorContext.second_pack]

theorem Window.eval_intersection (window : Window top placement base) (first second : N) :
    evalAt ladder top placement base (Numerical.binaryValue 2 first second) 1 =
      intersectionObject ladder top (level placement base 0) (level placement base 1) (evalAt ladder top placement base first 1) (evalAt ladder top placement base second 1) := by
  have readback := window.eval_raw_at (ladder := ladder) 2 (by decide) first second 1 1 1 (by rfl) (by rfl)
  change evalAt ladder top placement base (Numerical.binaryValue 2 first second) 1 =
    CoreSelectors.raw ladder top 2 (contextAt placement base 1 (evalAt ladder top placement base first 1) (evalAt ladder top placement base second 1)) at readback
  have low : SelectorContext.level 4 (contextAt placement base 1 (evalAt ladder top placement base first 1) (evalAt ladder top placement base second 1)) = level placement base 0 := window.context_level 1 0 4 rfl _ _
  have high : SelectorContext.level 5 (contextAt placement base 1 (evalAt ladder top placement base first 1) (evalAt ladder top placement base second 1)) = level placement base 1 := window.context_level 1 1 5 rfl _ _
  rw [readback,CoreSelectors.raw_intersection,low,high]
  simp only [contextAt,SelectorContext.first_pack,SelectorContext.second_pack]

theorem Window.eval_complement (window : Window top placement base) (first second : N) :
    evalAt ladder top placement base (Numerical.binaryValue 3 first second) 1 =
      complementObject ladder top (level placement base 0) (level placement base 1) (evalAt ladder top placement base first 1) := by
  have readback := window.eval_raw_at (ladder := ladder) 3 (by decide) first second 1 1 1 (by rfl) (by rfl)
  change evalAt ladder top placement base (Numerical.binaryValue 3 first second) 1 =
    CoreSelectors.raw ladder top 3 (contextAt placement base 1 (evalAt ladder top placement base first 1) (evalAt ladder top placement base second 1)) at readback
  have low : SelectorContext.level 4 (contextAt placement base 1 (evalAt ladder top placement base first 1) (evalAt ladder top placement base second 1)) = level placement base 0 := window.context_level 1 0 4 rfl _ _
  have high : SelectorContext.level 5 (contextAt placement base 1 (evalAt ladder top placement base first 1) (evalAt ladder top placement base second 1)) = level placement base 1 := window.context_level 1 1 5 rfl _ _
  rw [readback,CoreSelectors.raw_complement,low,high]
  simp only [contextAt,SelectorContext.first_pack]

end OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow
