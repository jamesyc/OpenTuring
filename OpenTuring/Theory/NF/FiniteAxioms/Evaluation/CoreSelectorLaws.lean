module
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CoreSelectors
public import OpenTuring.SetTheory.Supported.TypedRelationsLaws
import Mathlib.Tactic.FinCases

/-! Exact local readback of the pure membership selectors. The domain
guard is inactive for every bounded selection; the literal singleton has
the usual lower-input typing requirement. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CoreSelectors
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Supported
open OpenTuring.SetTheory.Supported.Tower
open OpenTuring.SetTheory.Supported.Tower.TypedOperations
open OpenTuring.SetTheory.Supported.Tower.TypedRelations

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)

theorem raw_singleton (context : V) : raw ladder top 0 context =
    singletonObject (SelectorContext.level 4 context) (SelectorContext.first context) := rfl

theorem raw_unordered (context : V) : raw ladder top 1 context =
    unorderedObject ladder top (SelectorContext.level 4 context) (SelectorContext.level 5 context)
      (SelectorContext.first context) (SelectorContext.second context) := rfl

theorem raw_intersection (context : V) : raw ladder top 2 context =
    intersectionObject ladder top (SelectorContext.level 4 context) (SelectorContext.level 5 context)
      (SelectorContext.first context) (SelectorContext.second context) := rfl

theorem raw_complement (context : V) : raw ladder top 3 context =
    complementObject ladder top (SelectorContext.level 4 context) (SelectorContext.level 5 context)
      (SelectorContext.first context) := rfl

omit [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem one_parameter (f : V → V) (context : V) :
    (fun i : Fin 1 => ![f] i context) = ![f context] := by
  funext i
  rw [Fin.fin_one_eq_zero i]
  rfl

omit [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem two_parameters (f g : V → V) (context : V) :
    (fun i : Fin 2 => ![f,g] i context) = ![f context,g context] := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => rw [Fin.fin_one_eq_zero i]; rfl

theorem raw_singletonLift (context : V) : raw ladder top 4 context =
    singletonLiftObject ladder top (SelectorContext.levels ![1,2,3,4,5] context) (SelectorContext.first context) := by
  change formulaObject ladder top _ 3 singletonLiftFormula (fun i => ![SelectorContext.first] i context) = _
  rw [one_parameter]
  rfl

theorem raw_tripleThird (context : V) : raw ladder top 5 context =
    tripleProjectionObject ladder top true (SelectorContext.levels ![0,1,2,3,4,5] context) (SelectorContext.first context) := by
  change formulaObject ladder top _ 4 (tripleProjectionFormula true) (fun i => ![SelectorContext.first] i context) = _
  rw [one_parameter]
  rfl

theorem raw_tripleSecond (context : V) : raw ladder top 6 context =
    tripleProjectionObject ladder top false (SelectorContext.levels ![0,1,2,3,4,5] context) (SelectorContext.first context) := by
  change formulaObject ladder top _ 4 (tripleProjectionFormula false) (fun i => ![SelectorContext.first] i context) = _
  rw [one_parameter]
  rfl

theorem raw_verticalCylinder (context : V) : raw ladder top 7 context =
    verticalCylinderObject ladder top (SelectorContext.levels ![2,3,4,5] context) (SelectorContext.first context) := by
  change formulaObject ladder top _ 2 verticalCylinderFormula (fun i => ![SelectorContext.first] i context) = _
  rw [one_parameter]
  rfl

theorem raw_universalColumn (context : V) : raw ladder top 8 context =
    universalColumnObject ladder top (SelectorContext.levels ![4,5,6,7,8] context) (SelectorContext.first context) := by
  change formulaObject ladder top _ 0 universalColumnFormula (fun i => ![SelectorContext.first] i context) = _
  rw [one_parameter]
  rfl

theorem raw_converse (context : V) : raw ladder top 9 context =
    converseObject ladder top (SelectorContext.levels ![2,3,4,5] context) (SelectorContext.first context) := by
  change formulaObject ladder top _ 2 converseFormula (fun i => ![SelectorContext.first] i context) = _
  rw [one_parameter]
  rfl

theorem raw_singletonClass (context : V) : raw ladder top 10 context =
    singletonClassObject ladder top (SelectorContext.levels ![3,4,5] context) := by
  change formulaObject ladder top _ 1 singletonClassFormula (fun i => (![] : Fin 0 → V → V) i context) = _
  simp only [Matrix.empty_eq]
  rfl

theorem raw_subsetRelation (context : V) : raw ladder top 11 context =
    subsetRelationObject ladder top (SelectorContext.levels ![1,2,3,4,5] context) := by
  change formulaObject ladder top _ 3 subsetRelationFormula (fun i => (![] : Fin 0 → V → V) i context) = _
  simp only [Matrix.empty_eq]
  rfl

theorem raw_difference (context : V) : raw ladder top 12 context =
    differenceWitness ladder top (SelectorContext.levels ![5,6] context)
      (SelectorContext.first context) (SelectorContext.second context) := by
  change formulaWitness ladder top _ 0 differenceWitnessFormula
    (fun i => ![SelectorContext.first,SelectorContext.second] i context) = _
  rw [two_parameters]
  rfl

theorem raw_firstProjection (context : V) : raw ladder top 13 context =
    pairProjection ladder top true (SelectorContext.level 5 context) (SelectorContext.level 6 context)
      (SelectorContext.level 7 context) (SelectorContext.first context) := rfl

theorem raw_secondProjection (context : V) : raw ladder top 14 context =
    pairProjection ladder top false (SelectorContext.level 5 context) (SelectorContext.level 6 context)
      (SelectorContext.level 7 context) (SelectorContext.first context) := rfl

theorem raw_singletonPreimage (context : V) : raw ladder top 15 context =
    singletonPreimageObject ladder top (SelectorContext.levels ![5,6] context) (SelectorContext.first context) := by
  change formulaWitness ladder top _ 0 singletonPreimageFormula (fun i => ![SelectorContext.first] i context) = _
  rw [one_parameter]
  rfl

theorem raw_universalFailure (context : V) : raw ladder top 16 context =
    universalFailureWitness ladder top (SelectorContext.levels ![4,5,6,7,8] context)
      (SelectorContext.first context) (SelectorContext.second context) := by
  change formulaWitness ladder top _ 1 universalFailureFormula
    (fun i => ![SelectorContext.first,SelectorContext.second] i context) = _
  rw [two_parameters]
  rfl

theorem raw_relativeDifference (context : V) : raw ladder top 17 context =
    relativeDifferenceWitness ladder top (SelectorContext.levels ![5,6] context)
      (SelectorContext.first context) (SelectorContext.second context) := by
  change formulaWitness ladder top _ 0 relativeDifferenceWitnessFormula
    (fun i => ![SelectorContext.first,SelectorContext.second] i context) = _
  rw [two_parameters]
  rfl

theorem raw_singletonImage (context : V) : raw ladder top 18 context =
    singletonImageObject ladder top (SelectorContext.levels ![3,4,5] context) (SelectorContext.first context) := by
  change formulaObject ladder top _ 1 singletonImageFormula (fun i => ![SelectorContext.first] i context) = _
  rw [one_parameter]
  rfl

theorem raw_default (tag : Fin 22) (unconstrained : 19 ≤ tag.val) (context : V) :
    raw ladder top tag context = typeDefault ladder top (SelectorContext.level 5 context) := by
  fin_cases tag <;> first | rfl | norm_num at unconstrained

theorem raw_mem_of_ne_zero (tag : Fin 22) (nonzero : tag ≠ 0) {context : V}
    (bounded : SelectorContext.level 5 context ∈ succ (top : V))
    (proper : SelectorContext.level 5 context ≠ 0) :
    raw ladder top tag context ∈ value (types ladder top) (SelectorContext.level 5 context) := by
  fin_cases tag
  · exact (nonzero rfl).elim
  · change raw ladder top (1 : Fin 22) context ∈ _
    rw [raw_unordered]
    exact unordered_mem ladder top bounded proper _ _
  · change raw ladder top (2 : Fin 22) context ∈ _
    rw [raw_intersection]
    exact intersection_mem ladder top bounded proper _ _
  · change raw ladder top (3 : Fin 22) context ∈ _
    rw [raw_complement]
    exact complement_mem ladder top bounded proper _
  · change raw ladder top (4 : Fin 22) context ∈ _
    rw [raw_singletonLift]
    exact formulaObject_mem ladder top (SelectorContext.levels ![1,2,3,4,5] context) 3 singletonLiftFormula
      ![SelectorContext.first context] bounded proper
  · change raw ladder top (5 : Fin 22) context ∈ _
    rw [raw_tripleThird]
    exact formulaObject_mem ladder top (SelectorContext.levels ![0,1,2,3,4,5] context) 4 (tripleProjectionFormula true)
      ![SelectorContext.first context] bounded proper
  · change raw ladder top (6 : Fin 22) context ∈ _
    rw [raw_tripleSecond]
    exact formulaObject_mem ladder top (SelectorContext.levels ![0,1,2,3,4,5] context) 4 (tripleProjectionFormula false)
      ![SelectorContext.first context] bounded proper
  · change raw ladder top (7 : Fin 22) context ∈ _
    rw [raw_verticalCylinder]
    exact formulaObject_mem ladder top (SelectorContext.levels ![2,3,4,5] context) 2 verticalCylinderFormula
      ![SelectorContext.first context] bounded proper
  · change raw ladder top (8 : Fin 22) context ∈ _
    rw [raw_universalColumn]
    exact formulaObject_mem ladder top (SelectorContext.levels ![4,5,6,7,8] context) 0 universalColumnFormula
      ![SelectorContext.first context] bounded proper
  · change raw ladder top (9 : Fin 22) context ∈ _
    rw [raw_converse]
    exact formulaObject_mem ladder top (SelectorContext.levels ![2,3,4,5] context) 2 converseFormula
      ![SelectorContext.first context] bounded proper
  · change raw ladder top (10 : Fin 22) context ∈ _
    rw [raw_singletonClass]
    exact formulaObject_mem ladder top (SelectorContext.levels ![3,4,5] context) 1 singletonClassFormula ![] bounded proper
  · change raw ladder top (11 : Fin 22) context ∈ _
    rw [raw_subsetRelation]
    exact formulaObject_mem ladder top (SelectorContext.levels ![1,2,3,4,5] context) 3 subsetRelationFormula ![] bounded proper
  · change raw ladder top (12 : Fin 22) context ∈ _
    rw [raw_difference]
    exact formulaWitness_mem ladder top (SelectorContext.levels ![5,6] context) 0 differenceWitnessFormula
      ![SelectorContext.first context,SelectorContext.second context] bounded proper
  · change raw ladder top (13 : Fin 22) context ∈ _
    rw [raw_firstProjection]
    exact pairProjection_mem ladder top true bounded proper _ _ _
  · change raw ladder top (14 : Fin 22) context ∈ _
    rw [raw_secondProjection]
    exact pairProjection_mem ladder top false bounded proper _ _ _
  · change raw ladder top (15 : Fin 22) context ∈ _
    rw [raw_singletonPreimage]
    exact formulaWitness_mem ladder top (SelectorContext.levels ![5,6] context) 0 singletonPreimageFormula
      ![SelectorContext.first context] bounded proper
  · change raw ladder top (16 : Fin 22) context ∈ _
    rw [raw_universalFailure]
    exact formulaWitness_mem ladder top (SelectorContext.levels ![4,5,6,7,8] context) 1 universalFailureFormula
      ![SelectorContext.first context,SelectorContext.second context] bounded proper
  · change raw ladder top (17 : Fin 22) context ∈ _
    rw [raw_relativeDifference]
    exact formulaWitness_mem ladder top (SelectorContext.levels ![5,6] context) 0 relativeDifferenceWitnessFormula
      ![SelectorContext.first context,SelectorContext.second context] bounded proper
  · change raw ladder top (18 : Fin 22) context ∈ _
    rw [raw_singletonImage]
    exact formulaObject_mem ladder top (SelectorContext.levels ![3,4,5] context) 1 singletonImageFormula
      ![SelectorContext.first context] bounded proper
  · exact typeDefault_mem ladder top bounded proper
  · exact typeDefault_mem ladder top bounded proper
  · exact typeDefault_mem ladder top bounded proper

theorem guarded_nonzero (tag : Fin 22) (nonzero : tag ≠ 0) {context : V}
    (bounded : SelectorContext.level 5 context ∈ succ (top : V))
    (proper : SelectorContext.level 5 context ≠ 0) :
    guarded ladder top tag context = raw ladder top tag context :=
  guarded_eq_raw ladder top tag (raw_mem_of_ne_zero ladder top tag nonzero bounded proper)

theorem guarded_singleton {context : V}
    (slice : ProperSlice top (SelectorContext.levels ![4,5] context))
    (inside : SelectorContext.first context ∈ value (types ladder top) (SelectorContext.level 4 context)) :
    guarded ladder top 0 context = singletonObject (SelectorContext.level 4 context) (SelectorContext.first context) := by
  rw [guarded_eq_raw ladder top 0
    (singleton_mem ladder top (slice.bounded 1) (slice.proper 0) (slice.increases 0) inside)]
  exact raw_singleton ladder top context

end OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CoreSelectors
