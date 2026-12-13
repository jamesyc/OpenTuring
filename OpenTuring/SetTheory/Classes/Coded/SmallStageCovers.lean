module
public import OpenTuring.SetTheory.Coding.TupleHistories
public import OpenTuring.SetTheory.Classes.Coded.StageRecursion
public import OpenTuring.SetTheory.Classes.TransitiveClassStages
public import OpenTuring.SetTheory.Classes.FiniteConstructibleSubsets
public import Foundation.FirstOrder.SetTheory.BST.BST
public import Foundation.FirstOrder.SetTheory.Basic.Misc
public import Foundation.FirstOrder.SetTheory.Ordinal
public import Foundation.FirstOrder.SetTheory.Recursion
public import Foundation.FirstOrder.SetTheory.Recursion.Seq
public import Foundation.FirstOrder.Tarski.Definability
public import OpenTuring.SetTheory.Rank.FoundationCollection
public import OpenTuring.SetTheory.Coding.FoundationOperations
public import OpenTuring.SetTheory.Classes.RelativeConstructibleSemantics
public import OpenTuring.SetTheory.Coding.SetSatisfaction
public import OpenTuring.SetTheory.Classes.RelativeConstructibleModel
public import OpenTuring.SetTheory.Coding.OrdinalFormula
public import OpenTuring.SetTheory.Classes.RelativeConstructibleFormulas
public import OpenTuring.SetTheory.Classes.Coded.SatisfactionAbsoluteness
public import OpenTuring.SetTheory.Classes.Coded.Sequences
public import OpenTuring.SetTheory.Classes.Coded.StageEnumeration
public import OpenTuring.SetTheory.Classes.Coded.TupleSemantics
public import OpenTuring.SetTheory.Graphs.DefinableGraphs
public import OpenTuring.SetTheory.Rank.SuccessorClosure
public import OpenTuring.SetTheory.Rank.CodedLevels
public import OpenTuring.SetTheory.Rank.CarrierPairs
public import OpenTuring.SetTheory.Rank.CarrierHistories
public import OpenTuring.SetTheory.Classes.TransitiveClass
public import OpenTuring.SetTheory.Rank.FoundationSemantics
public import Init.SimpLemmas
public import Mathlib.Order.BoundedOrder.Basic
public import Mathlib.Order.Defs.PartialOrder

public section


open OpenTuring.SetTheory.Coding.FormulaWords (tupleUniverse_eq_histories)

open OpenTuring.SetTheory.Classes (RelativeConstructible definableSubsets mem_definableSubsets mem_stage_limit relativeConstructibleStage relativeConstructibleStage_defines stage_successor stage_zero_of_transitive)

open OpenTuring.SetTheory.Recursion

open OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (TransitiveClass)
open OpenTuring.SetTheory.Graphs

open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint)

namespace OpenTuring.SetTheory.RelativeHierarchy

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.FormulaWords

open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevel_mono)
open OpenTuring.SetTheory.Graphs (parameterGraph parameterGraph_apply parameterGraph_definable parameterGraph_function tupleMapGraph tupleMapGraph_spec tupleMapGraph_definable value_of_entry functionGraphOver functionGraphOver_apply functionGraphOver_function paired_surjection)
open OpenTuring.SetTheory.Graphs (historySpace)
open OpenTuring.SetTheory.Choice (subset_retraction compose_onto)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private noncomputable def successorChartValue (parameters x : V) : V :=
  let C := kpair.π₁ parameters
  let head := kpair.π₁ (kpair.π₂ parameters)
  let previous := kpair.π₂ (kpair.π₂ parameters)
  let label := value head x
  let args := value (tupleMapGraph C previous) (kpair.π₂ (kpair.π₂ label))
  value (definableSubsetGraph C (range previous)) (⟨kpair.π₁ label, kpair.π₁ (kpair.π₂ label), args⟩ₖ : V)

private theorem successorChartValue_definable : ℒₛₑₜ-function₂[V] (successorChartValue : V → V → V) := by
  letI := tupleMapGraph_definable (V := V)
  letI := definableSubsetGraph_definable (V := V)
  unfold successorChartValue
  definability

noncomputable def successorChart (C head previous : V) : V :=
  parameterGraph successorChartValue successorChartValue_definable C (⟨C, head, previous⟩ₖ : V)

theorem successorChart_definable : ℒₛₑₜ-function₃[V] (successorChart : V → V → V → V) := by
  letI := parameterGraph_definable (successorChartValue (V := V)) (successorChartValue_definable (V := V))
  unfold successorChart
  definability

/-- The successor chart reuses the original carrier as its whole
domain. The fixed head chart supplies formula codes and parameter slots. -/
theorem successorChart_spec {C head previous S : V}
    (headFn : head ∈ (C ×ˢ ((ω : V) ×ˢ tupleUniverse C)) ^ C)
    (headOnto : range head = C ×ˢ ((ω : V) ×ˢ tupleUniverse C))
    (previousFn : previous ∈ S ^ C) (previousOnto : range previous = S)
    (describes : ∀ y ∈ definableSubsets S, ∃ w ∈ C, IsFormulaWord w ∧ ∃ i ∈ lh w, ∃ args ∈ tupleUniverse S,
      nodeArity w i = SetTheory.succ (lh args) ∧ ∀ a ∈ S, a ∈ y ↔ Satisfies S w i (args ⁀' a)) :
    successorChart C head previous ∈ (definableSubsets S) ^ C ∧ range (successorChart C head previous) = definableSubsets S := by
  let data : V := ⟨C, head, previous⟩ₖ
  obtain ⟨tupleFn, tupleOnto⟩ := tupleMapGraph_spec previousFn previousOnto
  obtain ⟨defFn, defOnto⟩ := definableSubsetGraph_spec (C := C) describes
  letI := IsFunction.of_mem headFn
  letI := IsFunction.of_mem tupleFn
  letI := IsFunction.of_mem defFn
  have reads {x w i args values y : V}
      (headAt : (⟨x, (⟨w, i, args⟩ₖ : V)⟩ₖ : V) ∈ head)
      (argsAt : (⟨args, values⟩ₖ : V) ∈ tupleMapGraph C previous)
      (outputs : (⟨(⟨w, i, values⟩ₖ : V), y⟩ₖ : V) ∈ definableSubsetGraph C S) :
      successorChartValue data x = y := by
    simp only [successorChartValue, data, kpair.π₁_kpair, kpair.π₂_kpair, previousOnto,
      value_of_entry headAt, value_of_entry argsAt, value_of_entry outputs]
  have bounded (x : V) (inside : x ∈ C) : successorChartValue data x ∈ definableSubsets S := by
    obtain ⟨label, labelIn, headAt⟩ := exists_of_mem_function headFn x inside
    obtain ⟨w, hw, _, rest, rfl⟩ := mem_prod_iff.mp labelIn
    obtain ⟨i, hi, args, inArgs, rfl⟩ := mem_prod_iff.mp rest
    obtain ⟨values, inValues, argsAt⟩ := exists_of_mem_function tupleFn args inArgs
    have inDefs : (⟨w, i, values⟩ₖ : V) ∈ C ×ˢ ((ω : V) ×ˢ tupleUniverse S) :=
      mem_prod_iff.mpr ⟨w, hw, _, mem_prod_iff.mpr ⟨i, hi, values, inValues, rfl⟩, rfl⟩
    obtain ⟨y, hy, atY⟩ := exists_of_mem_function defFn _ inDefs
    exact (reads headAt argsAt atY).symm ▸ hy
  have fn : successorChart C head previous ∈ (definableSubsets S) ^ C :=
    parameterGraph_function successorChartValue successorChartValue_definable _ _ data bounded
  refine ⟨fn, mem_ext_iff.mpr fun y => ?_⟩
  constructor
  · intro found
    obtain ⟨x, entry⟩ := mem_range_iff.mp found
    exact (mem_of_mem_functions fn entry).2
  · intro found
    obtain ⟨label, entry⟩ := mem_range_iff.mp (defOnto.symm ▸ found)
    obtain ⟨w, hw, _, rest, rfl⟩ := mem_prod_iff.mp (mem_of_mem_functions defFn entry).1
    obtain ⟨i, hi, values, inValues, rfl⟩ := mem_prod_iff.mp rest
    obtain ⟨args, argsAt⟩ := mem_range_iff.mp (tupleOnto.symm ▸ inValues)
    have source : (⟨w, i, args⟩ₖ : V) ∈ C ×ˢ ((ω : V) ×ˢ tupleUniverse C) :=
      mem_prod_iff.mpr ⟨w, hw, _, mem_prod_iff.mpr ⟨i, hi, args, (mem_of_mem_functions tupleFn argsAt).1, rfl⟩, rfl⟩
    obtain ⟨x, headAt⟩ := mem_range_iff.mp (headOnto.symm ▸ source)
    exact mem_range_of_kpair_mem ((parameterGraph_apply successorChartValue successorChartValue_definable C data x y).mpr
      ⟨(mem_of_mem_functions headFn headAt).1, (reads headAt argsAt entry).symm⟩)

private noncomputable def belowOrZero (a bound : V) : V := by
  classical
  exact if a ∈ bound then a else ∅

private theorem belowOrZero_definable : ℒₛₑₜ-function₂[V] (belowOrZero : V → V → V) := by
  let condition (y a bound : V) := (a ∈ bound ∧ y = a) ∨ (a ∉ bound ∧ y = ∅)
  have defined : ℒₛₑₜ-relation₃[V] condition := by unfold condition; definability
  exact defined.of_iff fun v => by
    by_cases h : v 1 ∈ v 2 <;> simp [belowOrZero, condition, h]

private noncomputable def limitChartValue (parameters x : V) : V :=
  let square := kpair.π₁ parameters
  let indices := kpair.π₁ (kpair.π₂ parameters)
  let prior := kpair.π₂ (kpair.π₂ parameters)
  let pair := value square x
  let i := belowOrZero (value indices (kpair.π₁ pair)) (lh prior)
  value (znth prior i) (kpair.π₂ pair)

private theorem limitChartValue_definable : ℒₛₑₜ-function₂[V] (limitChartValue : V → V → V) := by
  letI := belowOrZero_definable (V := V)
  unfold limitChartValue
  definability

noncomputable def limitChart (C square indices prior : V) : V :=
  parameterGraph limitChartValue limitChartValue_definable C (⟨square, indices, prior⟩ₖ : V)

theorem limitChart_definable : ℒₛₑₜ-function₄[V] (limitChart : V → V → V → V → V) := by
  letI := parameterGraph_definable (limitChartValue (V := V)) (limitChartValue_definable (V := V))
  unfold limitChart
  definability

/-- Below a fixed ordinal, the same index chart enumerates every
nonempty initial segment. The second coordinate reads the prior chart. -/
theorem limitChart_spec {C square indices prior : V} (bound level : Ordinal V) (fits : level ≤ bound)
    (positive : (∅ : V) ∈ (level : V))
    (pairFn : square ∈ (C ×ˢ C) ^ C) (pairOnto : range square = C ×ˢ C)
    (indexFn : indices ∈ (bound : V) ^ C) (indexOnto : range indices = (bound : V))
    (length : lh prior = (level : V)) (family : V → V)
    (chart : ∀ i ∈ (level : V), znth prior i ∈ family i ^ C ∧ range (znth prior i) = family i)
    (join : V) (joined : ∀ y, y ∈ join ↔ ∃ i ∈ (level : V), y ∈ family i) :
    limitChart C square indices prior ∈ join ^ C ∧ range (limitChart C square indices prior) = join := by
  let data : V := ⟨square, indices, prior⟩ₖ
  letI := IsFunction.of_mem pairFn
  letI := IsFunction.of_mem indexFn
  have reads {x a b j y : V} (pairs : (⟨x, (⟨a, b⟩ₖ : V)⟩ₖ : V) ∈ square)
      (select : belowOrZero (value indices a) (level : V) = j) (below : j ∈ (level : V))
      (entry : (⟨b, y⟩ₖ : V) ∈ znth prior j) : limitChartValue data x = y := by
    letI := IsFunction.of_mem (chart j below).1
    simp only [limitChartValue, data, kpair.π₁_kpair, kpair.π₂_kpair, value_of_entry pairs, length, select,
      value_of_entry entry]
  have bounded (x : V) (inside : x ∈ C) : limitChartValue data x ∈ join := by
    obtain ⟨p, hp, pairs⟩ := exists_of_mem_function pairFn x inside
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.mp hp
    let j := belowOrZero (value indices a) (level : V)
    have below : j ∈ (level : V) := by
      by_cases h : value indices a ∈ (level : V) <;> simp [j, belowOrZero, h, positive]
    obtain ⟨y, hy, entry⟩ := exists_of_mem_function (chart j below).1 b hb
    exact (joined _).mpr ⟨j, below, reads pairs rfl below entry ▸ hy⟩
  have fn : limitChart C square indices prior ∈ join ^ C :=
    parameterGraph_function limitChartValue limitChartValue_definable _ _ data bounded
  refine ⟨fn, mem_ext_iff.mpr fun y => ?_⟩
  constructor
  · intro hy
    obtain ⟨x, entry⟩ := mem_range_iff.mp hy
    exact (mem_of_mem_functions fn entry).2
  · intro hy
    obtain ⟨j, below, inStage⟩ := (joined y).mp hy
    obtain ⟨a, atJ⟩ := mem_range_iff.mp (indexOnto.symm ▸ fits j below)
    obtain ⟨b, atY⟩ := mem_range_iff.mp ((chart j below).2.symm ▸ inStage)
    have pair : (⟨a, b⟩ₖ : V) ∈ C ×ˢ C := mem_prod_iff.mpr
      ⟨a, (mem_of_mem_functions indexFn atJ).1, b, (mem_of_mem_functions (chart j below).1 atY).1, rfl⟩
    obtain ⟨x, atX⟩ := mem_range_iff.mp (pairOnto.symm ▸ pair)
    have select : belowOrZero (value indices a) (level : V) = j := by simp [belowOrZero, value_of_entry atJ, below]
    exact mem_range_of_kpair_mem ((parameterGraph_apply limitChartValue limitChartValue_definable C data x y).mpr
      ⟨(mem_of_mem_functions pairFn atX).1, (reads atX select below atY).symm⟩)

private noncomputable def smallChartStep (C head square indices initial prior : V) : V := by
  classical
  exact if lh prior = ∅ then initial else
    if lh prior = SetTheory.succ (⋃ˢ lh prior) then successorChart C head (znth prior (⋃ˢ lh prior))
    else limitChart C square indices prior

private theorem smallChartStep_definable (C head square indices initial : V) :
    ℒₛₑₜ-function₁[V] (smallChartStep C head square indices initial) := by
  let isBase (q : V) := lh q = ∅
  let isNext (q : V) := lh q = SetTheory.succ (⋃ˢ lh q)
  let reads (y q : V) := (isBase q ∧ y = initial) ∨
    (¬isBase q ∧ isNext q ∧ y = successorChart C head (znth q (⋃ˢ lh q))) ∨
    (¬isBase q ∧ ¬isNext q ∧ y = limitChart C square indices q)
  have base : (ℒₛₑₜ).Definable (fun v : Fin 2 → V => isBase (v 1)) := by unfold isBase; definability
  have next : (ℒₛₑₜ).Definable (fun v : Fin 2 → V => isNext (v 1)) := by unfold isNext; definability
  have initialValue : (ℒₛₑₜ).Definable (fun v : Fin 2 → V => v 0 = initial) := by definability
  have nextValue : (ℒₛₑₜ).Definable (fun v : Fin 2 → V =>
      v 0 = successorChart C head (znth (v 1) (⋃ˢ lh (v 1)))) := by
    letI := successorChart_definable (V := V)
    have previous : (ℒₛₑₜ).DefinableFunction (fun v : Fin 2 → V => znth (v 1) (⋃ˢ lh (v 1))) := by
      definability
    exact DefinableRel.comp (P := Eq) (DefinableFunction.projection 0)
      (DefinableFunction₃.comp (F := successorChart) (DefinableFunction.const C) (DefinableFunction.const head) previous)
  have limitValue : (ℒₛₑₜ).Definable (fun v : Fin 2 → V => v 0 = limitChart C square indices (v 1)) := by
    letI := limitChart_definable (V := V)
    exact DefinableRel.comp (P := Eq) (DefinableFunction.projection 0)
      (DefinableFunction₄.comp (F := limitChart) (DefinableFunction.const C) (DefinableFunction.const square)
        (DefinableFunction.const indices) (DefinableFunction.projection 1))
  have encoded : ℒₛₑₜ-relation[V] reads :=
    (base.and initialValue).or ((base.not.and (next.and nextValue)).or (base.not.and (next.not.and limitValue)))
  exact encoded.of_iff fun v => by
    change v 0 = smallChartStep C head square indices initial (v 1) ↔ reads (v 0) (v 1)
    by_cases zero : isBase (v 1)
    · rw [smallChartStep, ite_eq_left (show lh (v 1) = ∅ from zero)]
      simp [reads, zero]
    · rw [smallChartStep, ite_eq_right (show lh (v 1) ≠ ∅ from zero)]
      by_cases next : isNext (v 1)
      · rw [ite_eq_left (show lh (v 1) = SetTheory.succ (⋃ˢ lh (v 1)) from next)]
        simp [reads, zero, next]
      · rw [ite_eq_right (show lh (v 1) ≠ SetTheory.succ (⋃ˢ lh (v 1)) from next)]
        simp [reads, zero, next]

/-- One index chart onto an ordinal supplies every limit step of a
uniform recursion. Each stage has a chart with the same carrier domain. -/
theorem stage_enumerable_from_carrier {C head square indices initial : V} (bound β : Ordinal V) (below : β ≤ bound)
    (headFn : head ∈ (C ×ˢ ((ω : V) ×ˢ tupleUniverse C)) ^ C)
    (headOnto : range head = C ×ˢ ((ω : V) ×ˢ tupleUniverse C))
    (pairFn : square ∈ (C ×ˢ C) ^ C) (pairOnto : range square = C ×ˢ C)
    (indexFn : indices ∈ (bound : V) ^ C) (indexOnto : range indices = (bound : V))
    (baseFn : initial ∈ relativeConstructibleStage C (∅ : V) ^ C)
    (baseOnto : range initial = relativeConstructibleStage C (∅ : V))
    (describes : ∀ S y, y ∈ definableSubsets S →
      ∃ w ∈ C, IsFormulaWord w ∧ ∃ i ∈ lh w, ∃ args ∈ tupleUniverse S,
        nodeArity w i = SetTheory.succ (lh args) ∧ ∀ a ∈ S, a ∈ y ↔ Satisfies S w i (args ⁀' a)) :
    ∃ f ∈ relativeConstructibleStage C (β : V) ^ C, range f = relativeConstructibleStage C (β : V) := by
  let step := smallChartStep C head square indices initial
  obtain ⟨f, records, length⟩ := Replacement.attempt_function_exists step
    (smallChartStep_definable C head square indices initial) β.succ
  let P (i : V) := i ∈ lh f → i ⊆ (bound : V) →
    znth f i ∈ relativeConstructibleStage C i ^ C ∧ range (znth f i) = relativeConstructibleStage C i
  have defined : ℒₛₑₜ-predicate[V] P := by
    letI := (relativeConstructibleStage_defines (V := V)).to_definable
    unfold P
    definability
  have each : ∀ i : Ordinal V, P i.val := by
    apply transfinite_induction P defined
    intro i earlier hi fits
    let prior := f ↾ (i : V)
    have sub : (i : V) ⊆ lh f := (isOrdinal_lh f).toIsTransitive.transitive _ hi
    have len : lh prior = (i : V) := records.1.lh_restrict sub
    have reads : znth f (i : V) = step prior := (records.2 _ hi _).mp (records.1.znth hi)
    have earlierReads (j : V) (hj : j ∈ (i : V)) : znth prior j = znth f j :=
      (records.1.restrict sub).znth_eq_of_mem (kpair_mem_restrict_iff.mpr ⟨records.1.znth (sub j hj), hj⟩)
    have charts (j : V) (hj : j ∈ (i : V)) :
        znth prior j ∈ relativeConstructibleStage C j ^ C ∧ range (znth prior j) = relativeConstructibleStage C j := by
      rw [earlierReads j hj]
      exact earlier (IsOrdinal.of_mem hj).toOrdinal hj (sub _ hj)
        (subset_trans (i.ordinal.toIsTransitive.transitive j hj) fits)
    change znth f i.val ∈ relativeConstructibleStage C i.val ^ C ∧
      range (znth f i.val) = relativeConstructibleStage C i.val
    rw [reads]
    change smallChartStep C head square indices initial prior ∈ relativeConstructibleStage C i.val ^ C ∧
      range (smallChartStep C head square indices initial prior) = relativeConstructibleStage C i.val
    by_cases zero : (i : V) = ∅
    · simpa only [smallChartStep, len, zero, ite_true] using And.intro baseFn baseOnto
    by_cases next : (i : V) = SetTheory.succ (⋃ˢ (i : V))
    · let j := ⋃ˢ (i : V)
      have jIn : j ∈ (i : V) := next.symm ▸ mem_succ_self j
      let θ := (IsOrdinal.of_mem jIn).toOrdinal
      have shape : relativeConstructibleStage C i.val = definableSubsets (relativeConstructibleStage C j) :=
        (congrArg (relativeConstructibleStage C) next).trans (stage_successor C θ)
      rw [smallChartStep, len, ite_eq_right zero, ite_eq_left next, shape]
      exact successorChart_spec headFn headOnto (charts j jIn).1 (charts j jIn).2 (describes _)
    · have pos : (∅ : V) ∈ (i : V) := by
        have strict : (⊥ : Ordinal V) < i := bot_lt_iff_ne_bot.mpr fun h => zero (congrArg Ordinal.val h)
        exact strict
      rw [smallChartStep, len, ite_eq_right zero, ite_eq_right next]
      exact limitChart_spec bound i fits pos pairFn pairOnto indexFn indexOnto len
        (relativeConstructibleStage C) charts (relativeConstructibleStage C i.val)
        (mem_stage_limit C i zero next)
  have slot : β.val ∈ lh f := length.symm ▸ mem_succ_self _
  obtain ⟨fn, onto⟩ := each β slot below
  exact ⟨znth f β.val, fn, onto⟩

/-- A carrier that covers its square can add one point to any set it
enumerates. -/
theorem carrier_chart_insert {C A added square source a b : V} (ha : a ∈ C) (hb : b ∈ C)
    (different : b ≠ a) (paired : square ∈ (C ×ˢ C) ^ C) (pairOnto : range square = C ×ˢ C)
    (sourceFn : source ∈ A ^ C) (sourceOnto : range source = A) :
    ∃ g ∈ insert added A ^ C, range g = insert added A := by
  classical
  let out (p : V) := if kpair.π₂ p = a then value source (kpair.π₁ p) else added
  have defined : ℒₛₑₜ-function₁[V] out := by
    let reads (y p : V) :=
      (kpair.π₂ p = a ∧ y = value source (kpair.π₁ p)) ∨ (kpair.π₂ p ≠ a ∧ y = added)
    have relation : ℒₛₑₜ-relation[V] reads := by unfold reads; definability
    exact relation.of_iff fun v => by
      by_cases h : kpair.π₂ (v 1) = a <;> simp [reads, out, h]
  letI := IsFunction.of_mem sourceFn
  let f := functionGraphOver (C ×ˢ C) out defined
  have fn : f ∈ insert added A ^ (C ×ˢ C) := functionGraphOver_function _ _ out defined (by
    intro p hp
    obtain ⟨x, hx, y, _, rfl⟩ := mem_prod_iff.mp hp
    by_cases h : y = a
    · simp only [out, kpair.π₁_kpair, kpair.π₂_kpair, ite_eq_left h]
      exact mem_insert.mpr (.inr (sourceOnto ▸ value_mem_range sourceFn hx))
    · simp [out, h])
  have onto : range f = insert added A := by
    apply mem_ext_iff.mpr
    intro y
    constructor
    · intro h
      obtain ⟨x, edge⟩ := mem_range_iff.mp h
      exact (mem_of_mem_functions fn edge).2
    · intro h
      rcases mem_insert.mp h with same | inA
      · subst y
        exact mem_range_of_kpair_mem ((functionGraphOver_apply _ out defined (⟨a, b⟩ₖ : V) added).mpr
          ⟨mem_prod_iff.mpr ⟨a, ha, b, hb, rfl⟩, by simp [out, different]⟩)
      · obtain ⟨x, entry⟩ := mem_range_iff.mp (sourceOnto.symm ▸ inA)
        have xIn := (mem_of_mem_functions sourceFn entry).1
        exact mem_range_of_kpair_mem ((functionGraphOver_apply _ out defined (⟨x, a⟩ₖ : V) y).mpr
          ⟨mem_prod_iff.mpr ⟨x, xIn, a, ha, rfl⟩, by simp [out, value_of_entry entry]⟩)
  exact ⟨compose square f, compose_function paired fn, compose_onto fn pairOnto onto⟩

theorem initial_chart_from_pairs {C square a b : V} (transitive : IsTransitive C) (ha : a ∈ C) (hb : b ∈ C)
    (different : b ≠ a) (paired : square ∈ (C ×ˢ C) ^ C) (pairOnto : range square = C ×ˢ C) :
    ∃ g ∈ relativeConstructibleStage C (∅ : V) ^ C, range g = relativeConstructibleStage C (∅ : V) := by
  rw [stage_zero_of_transitive transitive]
  obtain ⟨source, sourceFn, sourceOnto⟩ := subset_retraction (subset_refl C) (show IsNonempty C from ⟨a, ha⟩)
  exact carrier_chart_insert ha hb different paired pairOnto sourceFn sourceOnto

theorem tuple_chart_from_pairs {C square tuples a : V} (ha : a ∈ C) (naturals : (ω : V) ⊆ C)
    (paired : square ∈ (C ×ˢ C) ^ C) (pairOnto : range square = C ×ˢ C)
    (tupleFn : tuples ∈ historySpace (ω : V) C ^ (C ×ˢ (ω : V)))
    (tupleOnto : range tuples = historySpace (ω : V) C) :
    ∃ g ∈ tupleUniverse C ^ C, range g = tupleUniverse C := by
  have subset : C ×ˢ (ω : V) ⊆ C ×ˢ C := by
    intro p hp
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp hp
    exact mem_prod_iff.mpr ⟨x, hx, y, naturals _ hy, rfl⟩
  have nonempty : IsNonempty (C ×ˢ (ω : V)) :=
    ⟨⟨a, (0 : V)⟩ₖ, mem_prod_iff.mpr ⟨a, ha, 0, zero_mem_ω, rfl⟩⟩
  obtain ⟨retract, retractFn, retractOnto⟩ := subset_retraction subset nonempty
  let chart := compose square retract
  have chartFn : chart ∈ (C ×ˢ (ω : V)) ^ C := compose_function paired retractFn
  have chartOnto : range chart = C ×ˢ (ω : V) := compose_onto retractFn pairOnto retractOnto
  rw [tupleUniverse_eq_histories]
  exact ⟨compose chart tuples, compose_function chartFn tupleFn, compose_onto tupleFn chartOnto tupleOnto⟩

theorem head_chart_from_pairs {C square tuples a : V} (ha : a ∈ C) (naturals : (ω : V) ⊆ C)
    (paired : square ∈ (C ×ˢ C) ^ C) (pairOnto : range square = C ×ˢ C)
    (tupleFn : tuples ∈ historySpace (ω : V) C ^ (C ×ˢ (ω : V)))
    (tupleOnto : range tuples = historySpace (ω : V) C) :
    ∃ head ∈ (C ×ˢ ((ω : V) ×ˢ tupleUniverse C)) ^ C,
      range head = C ×ˢ ((ω : V) ×ˢ tupleUniverse C) := by
  obtain ⟨_, tFn, tOnto⟩ := tuple_chart_from_pairs ha naturals paired pairOnto tupleFn tupleOnto
  obtain ⟨project, pFn, pOnto⟩ := subset_retraction naturals (show IsNonempty (ω : V) from inferInstance)
  obtain ⟨tail, tailFn, tailOnto⟩ := paired_surjection paired pairOnto pFn pOnto tFn tOnto
  obtain ⟨self, selfFn, selfOnto⟩ := subset_retraction (subset_refl C) (show IsNonempty C from ⟨a, ha⟩)
  exact paired_surjection paired pairOnto selfFn selfOnto tailFn tailOnto

section InsideTheClass

variable {X : V} [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- An ordinal enumerated by the carrier suffices to enumerate its
constructible stage, with the chart itself in the constructible model. -/
theorem carrier_enumerates_small_stage (γ β α : Ordinal V) (fits : β ≤ α) (closed : OpenTuring.SetTheory.Rank.SuccClosed γ)
    (naturals : (ω : V) ⊆ cumulativeLevel (γ : V)) (carrier : X = cumulativeLevel (γ.succ : V))
    (p : ConstructiblePoint X) (indexFn : p.val ∈ (α : V) ^ X) (indexOnto : range p.val = (α : V)) :
    ∃ f : V, RelativeConstructible X f ∧ f ∈ relativeConstructibleStage X β.val ^ X ∧
      range f = relativeConstructibleStage X β.val := by
  let C := basePoint X
  let index : ConstructiblePoint X := ⟨α, OpenTuring.SetTheory.Classes.ordinal_in_class X α⟩
  let order := ((TransitiveClass.ordinal_iff index).mpr α.ordinal).toOrdinal
  let level : ConstructiblePoint X := ⟨β, OpenTuring.SetTheory.Classes.ordinal_in_class X β⟩
  let levelOrder := ((TransitiveClass.ordinal_iff level).mpr β.ordinal).toOrdinal
  have insideFit : levelOrder ≤ order := (TransitiveClass.subset_iff level index).mpr fits
  have lowerInX : (ω : V) ⊆ X := by
    rw [carrier]
    exact subset_trans naturals (cumulativeLevel_mono (le_of_lt γ.lt_succ))
  have naturalIn : (ω : ConstructiblePoint X) ⊆ C := by
    intro x hx
    exact lowerInX _ ((TransitiveClass.omega_val (P := RelativeConstructible X) TransitiveClass.ContainsOmega.omega_mem) ▸ (show x.val ∈ (ω : ConstructiblePoint X).val from hx))
  have zero : (0 : ConstructiblePoint X) ∈ C := naturalIn _ zero_mem_ω
  have one : (1 : ConstructiblePoint X) ∈ C := naturalIn _ (ofNat_mem_ω 1)
  obtain ⟨square, squareFn, squareOnto⟩ := RankStage.class_carrier_square C γ closed naturals carrier
  have rankIn : RelativeConstructible X (cumulativeLevel (γ.succ : V)) := carrier ▸ C.property
  obtain ⟨tuples, tupleFn, tupleOnto⟩ := carrier_enumerates_finite_sequences γ closed naturals rankIn
  have name : (⟨cumulativeLevel (γ.succ : V), rankIn⟩ : ConstructiblePoint X) = C := Subtype.ext carrier.symm
  obtain ⟨head, headFn, headOnto⟩ := head_chart_from_pairs zero naturalIn squareFn squareOnto
    (name ▸ tupleFn) (name ▸ tupleOnto)
  have transitive : IsTransitive X := carrier.symm ▸ OpenTuring.SetTheory.Rank.level_transitive γ.succ
  obtain ⟨base, baseFn, baseOnto⟩ := initial_chart_from_pairs
    ((TransitiveClass.transitive_iff C).mpr transitive) zero one SetTheory.one_ne_zero squareFn squareOnto
  have declared (S y : ConstructiblePoint X) (hy : y ∈ definableSubsets S) :
      ∃ w ∈ C, IsFormulaWord w ∧ ∃ i ∈ lh w, ∃ args ∈ tupleUniverse S,
        nodeArity w i = SetTheory.succ (lh args) ∧ ∀ a ∈ S, a ∈ y ↔ Satisfies S w i (args ⁀' a) :=
    carrier_definition C γ closed naturals carrier
      ((mem_definableSubsets _ _).mp (definableSubsets_val S ▸ hy)).2
  obtain ⟨f, fn, onto⟩ := stage_enumerable_from_carrier order levelOrder insideFit headFn headOnto
    squareFn squareOnto ((class_function_iff p C index).mpr indexFn)
    (Subtype.ext ((class_range_val p).trans indexOnto)) baseFn baseOnto declared
  let S := relativeConstructibleStage C level
  have stage : S.val = relativeConstructibleStage X β.val :=
    TransitiveClass.stage_val_at_ambient_ordinal C transitive (OpenTuring.SetTheory.Classes.ordinal_in_class X) β
  have outerFn := (class_function_iff f C S).mp fn
  have outerOnto := (class_range_val f).symm.trans (congrArg Subtype.val onto)
  exact ⟨f.val, f.property, stage ▸ outerFn, outerOnto.trans stage⟩

end InsideTheClass

end OpenTuring.SetTheory.RelativeHierarchy
