module
public import OpenTuring.SetTheory.Coding.TupleHistories
public import OpenTuring.SetTheory.Classes.Coded.SatisfactionAbsoluteness
public import OpenTuring.SetTheory.Classes.FiniteConstructibleSubsets
public import OpenTuring.SetTheory.Graphs.FiniteTupleSurjection
public import OpenTuring.SetTheory.Order.FiniteSequenceOrder
public import OpenTuring.SetTheory.Choice.OrdinalCoverFinite
public import OpenTuring.SetTheory.Rank.CarrierPairs
public import OpenTuring.SetTheory.Rank.CarrierHistories
public import OpenTuring.FirstOrder.MembershipFragment
public import OpenTuring.Store

public section


open OpenTuring.SetTheory.Coding.FormulaWords (tupleUniverse_eq_histories)

open OpenTuring.SetTheory.Classes (class_mem definableSubsets definableSubsets_defines mem_definableSubsets relativeConstructibleStage stage_in_class stage_zero_of_transitive subset_defined_by_fragment)

open OpenTuring.SetTheory.Recursion

open OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion


open OpenTuring.SetTheory.Coding.FormulaWords (satisfiesDef arityDef formulaWordDef tupleUniverseDef)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (TransitiveClass)
open OpenTuring.SetTheory.Graphs

open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint)

namespace OpenTuring.SetTheory.RelativeHierarchy

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory

open OpenTuring.SetTheory.Classes (definableSubsetsDef)
open OpenTuring.SetTheory.Coding.FormulaWords
open OpenTuring.SetTheory.Coding.AssignmentCode (Domain)
open OpenTuring.SetTheory.Graphs (parameterGraph parameterGraphDef parameterGraph_defines parameterGraph_function parameterGraph_apply tupleUniverseValueDef tupleUniverseValue_defines)
open OpenTuring.SetTheory.Choice (OrdinalCover)
open OpenTuring.SetTheory.Graphs (coverProductCode coverProductCode_spec coverProductCodeDef coverProductCode_defines coverComposeCode coverComposeCode_spec coverComposeCodeDef coverComposeCode_defines coverOrdinalCode coverOrdinalCode_spec coverOrdinalCodeDef coverOrdinalCode_defines zippedTupleGraph zippedTupleGraph_spec zippedTupleGraphDef zippedTupleGraph_defines tupleMapGraph tupleMapGraph_spec tupleMapGraphDef tupleMapGraph_defines)
open OpenTuring.SetTheory.Choice (CoverCode)
open OpenTuring.SetTheory.Collapse (finiteSequences finiteSequenceListing finiteSequenceListing_spec finiteSequenceListingDef finiteSequenceListing_defines)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] {X : V}
variable [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "Point" => ConstructiblePoint X

@[expose] def StageEnumerable (X : V) [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (β : Ordinal V) : Prop :=
  let stage : ConstructiblePoint X := ⟨relativeConstructibleStage X (β : V), stage_in_class X β⟩
  OrdinalCover (basePoint X) stage

theorem base_stage_enumerable (transitive : IsTransitive X) (populated : IsNonempty X) :
    StageEnumerable X (⊥ : Ordinal V) := by
  let C := basePoint X
  let S : Point := ⟨relativeConstructibleStage X ((⊥ : Ordinal V) : V), stage_in_class X ⊥⟩
  have nonempty : IsNonempty C := by
    obtain ⟨x, hx⟩ := populated.nonempty
    exact ⟨⟨x, class_mem C.property hx⟩, hx⟩
  have stage : S = insert C C := by
    apply Subtype.ext
    rw [TransitiveClass.insert_val]
    exact stage_zero_of_transitive transitive
  change OrdinalCover C S
  rw [stage]
  exact (OrdinalCover.carrier C).insert_point nonempty C

private noncomputable def descriptorWord (p : V) := kpair.π₁ p
private noncomputable def descriptorIndex (p : V) := kpair.π₁ (kpair.π₂ p)
private noncomputable def descriptorTuple (p : V) := kpair.π₂ (kpair.π₂ p)

private def DescriptorValid (S p : V) : Prop := IsFormulaWord (descriptorWord p) ∧
  descriptorIndex p ∈ lh (descriptorWord p) ∧ descriptorTuple p ∈ tupleUniverse S ∧
  nodeArity (descriptorWord p) (descriptorIndex p) = SetTheory.succ (lh (descriptorTuple p))

private def DescriptorSat (S p a : V) : Prop :=
  Satisfies S (descriptorWord p) (descriptorIndex p) (descriptorTuple p ⁀' a)

private def descriptorPartsDef : SetTheorySemisentence 4 :=
  “p word i args. ∃ tail, !kpair.π₁.dfn word p ∧ !kpair.π₂.dfn tail p ∧ !kpair.π₁.dfn i tail ∧ !kpair.π₂.dfn args tail”

private theorem descriptorParts_defines :
    Defined (fun v : Fin 4 → V => v 1 = descriptorWord (v 0) ∧ v 2 = descriptorIndex (v 0) ∧ v 3 = descriptorTuple (v 0))
      descriptorPartsDef :=
  .mk fun v => by simp [descriptorPartsDef, descriptorWord, descriptorIndex, descriptorTuple,
    kpair.π₁.defined.iff, kpair.π₂.defined.iff, Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

private def descriptorValidDef : SetTheorySemisentence 2 :=
  “S p. ∃ word i args len size arity, !descriptorPartsDef p word i args ∧ !formulaWordDef word ∧
    !lh.dfn len word ∧ i ∈ len ∧ !tupleUniverseDef S args ∧ !lh.dfn size args ∧ !succ.dfn arity size ∧ !arityDef arity word i”

private theorem descriptorValid_defines : ℒₛₑₜ-relation[V] DescriptorValid via descriptorValidDef :=
  .mk fun v => by simp [descriptorValidDef, DescriptorValid, descriptorParts_defines.iff, formulaWord_defines.iff,
    lh.defined.iff, tupleUniverse_defines.iff, succ.defined.iff, arity_defines.iff,
    Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const, eq_comm]

private def descriptorSatDef : SetTheorySemisentence 3 :=
  “S p a. ∃ word i args tuple, !descriptorPartsDef p word i args ∧ !seqCons.dfn tuple args a ∧ !satisfiesDef S word i tuple”

private theorem descriptorSat_defines : ℒₛₑₜ-relation₃[V] DescriptorSat via descriptorSatDef :=
  .mk fun v => by simp [descriptorSatDef, DescriptorSat, descriptorParts_defines.iff, seqCons.defined.iff,
    satisfies_defines.iff, Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

private theorem descriptorSat_definable : ℒₛₑₜ-relation₃[V] (DescriptorSat : V → V → V → Prop) :=
  descriptorSat_defines.to_definable

noncomputable def descriptorValue (S p : V) : V := by
  classical
  letI := descriptorSat_definable (V := V)
  have selected : ℒₛₑₜ-predicate[V] (DescriptorSat S p) :=
    DefinableRel₃.comp (P := DescriptorSat) (DefinableFunction.const S)
      (DefinableFunction.const p) (DefinableFunction.projection 0)
  exact if DescriptorValid S p then sep S (DescriptorSat S p) selected else ∅

private def descriptorValueDef : SetTheorySemisentence 3 :=
  “out S p. (!descriptorValidDef S p ∧ ∀ a, a ∈ out ↔ a ∈ S ∧ !descriptorSatDef S p a) ∨
    (¬!descriptorValidDef S p ∧ !isEmpty out)”

private theorem descriptorValue_defines : ℒₛₑₜ-function₂[V] (descriptorValue : V → V → V) via descriptorValueDef := by
  have empty : Defined (fun v : Fin 1 → V => v 0 = ∅) isEmpty :=
    .mk fun v => by simpa [isEmpty, SetTheory.IsEmpty] using (isEmpty_iff_eq_empty (x := v 0))
  exact .mk fun v => by
    by_cases good : DescriptorValid (v 1) (v 2)
    · simp [descriptorValueDef, descriptorValue, good, mem_ext_iff (x := v 0), mem_sep_iff,
        descriptorValid_defines.iff, descriptorSat_defines.iff, empty.iff, Matrix.comp_vecCons',
        Function.comp_def, Matrix.vec_single_eq_const]
    · simp [descriptorValueDef, descriptorValue, good, descriptorValid_defines.iff, empty.iff,
        Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

theorem descriptorValue_definable : ℒₛₑₜ-function₂[V] (descriptorValue : V → V → V) :=
  descriptorValue_defines.to_definable

private theorem descriptorValue_reads {S p a : V} (valid : DescriptorValid S p) :
    a ∈ descriptorValue S p ↔ a ∈ S ∧ DescriptorSat S p a := by
  simp [descriptorValue, valid, mem_sep_iff]

noncomputable def definableSubsetGraph (C S : V) : V :=
  parameterGraph descriptorValue descriptorValue_definable (C ×ˢ ((ω : V) ×ˢ tupleUniverse S)) S

def definableSubsetGraphDef : SetTheorySemisentence 3 :=
  “g C S. ∃ N tuples indices inputs, !isω N ∧ !tupleUniverseValueDef tuples S ∧ !prod.dfn indices N tuples ∧
    !prod.dfn inputs C indices ∧ !(parameterGraphDef descriptorValueDef) g inputs S”

theorem definableSubsetGraph_defines : ℒₛₑₜ-function₂[V] (definableSubsetGraph : V → V → V) via definableSubsetGraphDef := by
  have graph := parameterGraph_defines (descriptorValue_defines (V := V))
  exact .mk fun v => by simp [definableSubsetGraphDef, definableSubsetGraph, ω.defined.iff,
    tupleUniverseValue_defines.iff, prod.defined.iff, graph.iff, Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

theorem definableSubsetGraph_definable : ℒₛₑₜ-function₂[V] (definableSubsetGraph : V → V → V) :=
  definableSubsetGraph_defines.to_definable

theorem definableSubsetGraph_spec {C S : V}
    (describes : ∀ y ∈ definableSubsets S, ∃ w ∈ C, IsFormulaWord w ∧ ∃ i ∈ lh w, ∃ args ∈ tupleUniverse S,
      nodeArity w i = SetTheory.succ (lh args) ∧ ∀ a ∈ S, a ∈ y ↔ Satisfies S w i (args ⁀' a)) :
    definableSubsetGraph C S ∈ (definableSubsets S) ^ (C ×ˢ ((ω : V) ×ˢ tupleUniverse S)) ∧
      range (definableSubsetGraph C S) = definableSubsets S := by
  have empty : (∅ : V) ∈ definableSubsets S :=
    subset_defined_by_fragment (.bot : OpenTuring.FirstOrder.MembershipFragment.Formula 1) (![] : Fin 0 → Domain (fun x y : V => x ∈ y) S)
      (empty_subset S) (fun _ => by simp [OpenTuring.FirstOrder.MembershipFragment.Formula.eval])
  have bounded (p : V) (_ : p ∈ C ×ˢ ((ω : V) ×ˢ tupleUniverse S)) : descriptorValue S p ∈ definableSubsets S := by
    by_cases good : DescriptorValid S p
    · have wf := good.1
      have i := good.2.1
      have args := good.2.2.1
      have arity := good.2.2.2
      exact (mem_definableSubsets _ S).mpr ⟨fun _ h => ((descriptorValue_reads good).mp h).1,
        descriptorWord p, wf, descriptorIndex p, i, descriptorTuple p, args, arity,
        fun _ ha => (descriptorValue_reads good).trans (and_iff_right ha)⟩
    · simpa [descriptorValue, good] using empty
  have graph : definableSubsetGraph C S ∈ (definableSubsets S) ^ (C ×ˢ ((ω : V) ×ˢ tupleUniverse S)) :=
    parameterGraph_function descriptorValue descriptorValue_definable _ _ S bounded
  refine ⟨graph, mem_ext_iff.mpr fun y => ?_⟩
  constructor
  · intro found
    obtain ⟨p, entry⟩ := mem_range_iff.mp found
    exact (mem_of_mem_functions graph entry).2
  · intro hy
    obtain ⟨w, hw, wf, i, hi, args, argsIn, arity, holds⟩ := describes y hy
    let p : V := ⟨w, i, args⟩ₖ
    have natural : i ∈ (ω : V) := (show IsOrdinal (ω : V) from inferInstance).toIsTransitive.transitive _ wf.2.1 _ hi
    have pIn : p ∈ C ×ˢ ((ω : V) ×ˢ tupleUniverse S) :=
      mem_prod_iff.mpr ⟨w, hw, _, mem_prod_iff.mpr ⟨i, natural, args, argsIn, rfl⟩, rfl⟩
    have well : DescriptorValid S p := by simp [DescriptorValid, p, descriptorWord, descriptorIndex, descriptorTuple, wf, hi, argsIn, arity]
    have sub := ((mem_definableSubsets y S).mp hy).1
    have correct : y = descriptorValue S p := by
      apply mem_ext_iff.mpr
      intro a
      refine (Iff.trans ?_ (descriptorValue_reads well).symm)
      simpa only [DescriptorSat, p, descriptorWord, descriptorIndex, descriptorTuple, kpair.π₁_kpair, kpair.π₂_kpair] using
        (show a ∈ y ↔ a ∈ S ∧ Satisfies S w i (args ⁀' a) from
          ⟨fun h => ⟨sub a h, (holds a (sub a h)).mp h⟩, fun ⟨ha, selected⟩ => (holds a ha).mpr selected⟩)
    exact mem_range_of_kpair_mem
      ((parameterGraph_apply descriptorValue descriptorValue_definable _ S p y).mpr ⟨pIn, correct⟩)

/-- Advance the coded state of a stage enumeration. The fixed data are
the carrier, its pair decoder, and its covers of tuples, itself and ω. -/
@[expose] noncomputable def successorCoverState (data state : V) : V :=
  let C := kpair.π₁ data
  let extras := kpair.π₂ data
  let pairs := kpair.π₁ extras
  let fixed := kpair.π₂ extras
  let carrierTuples := kpair.π₁ fixed
  let self := kpair.π₁ (kpair.π₂ fixed)
  let omega := kpair.π₂ (kpair.π₂ fixed)
  let S := kpair.π₁ state
  let previous := kpair.π₂ state
  let α := kpair.π₁ previous
  let ordinalChart := finiteSequenceListing (tupleUniverse α)
  let ordinalTuples := coverComposeCode (coverOrdinalCode C (kpair.π₁ ordinalChart)) (kpair.π₂ ordinalChart)
  let together := coverProductCode C pairs carrierTuples ordinalTuples
  let zipped := coverComposeCode together (zippedTupleGraph C α)
  let image := coverComposeCode zipped (tupleMapGraph (C ×ˢ α) (kpair.π₂ previous))
  let descriptions := coverProductCode C pairs self (coverProductCode C pairs omega image)
  ⟨definableSubsets S, coverComposeCode descriptions (definableSubsetGraph C S)⟩ₖ

def successorCoverStateDef : SetTheorySemisentence 3 :=
  “out data state. ∃ C extras pairs fixed ct rest self omega S previous a prevMap tuples chart len enum num
      ordinalTuples together zipper zipped inputs mapping images byIndex descriptions next decode cover,
    !kpair.π₁.dfn C data ∧ !kpair.π₂.dfn extras data ∧ !kpair.π₁.dfn pairs extras ∧ !kpair.π₂.dfn fixed extras ∧
    !kpair.π₁.dfn ct fixed ∧ !kpair.π₂.dfn rest fixed ∧ !kpair.π₁.dfn self rest ∧ !kpair.π₂.dfn omega rest ∧
    !kpair.π₁.dfn S state ∧ !kpair.π₂.dfn previous state ∧ !kpair.π₁.dfn a previous ∧ !kpair.π₂.dfn prevMap previous ∧
    !tupleUniverseValueDef tuples a ∧ !finiteSequenceListingDef chart tuples ∧ !kpair.π₁.dfn len chart ∧ !kpair.π₂.dfn enum chart ∧
    !coverOrdinalCodeDef num C len ∧ !coverComposeCodeDef ordinalTuples num enum ∧
    !coverProductCodeDef together C pairs ct ordinalTuples ∧ !zippedTupleGraphDef zipper C a ∧
    !coverComposeCodeDef zipped together zipper ∧ !prod.dfn inputs C a ∧ !tupleMapGraphDef mapping inputs prevMap ∧
    !coverComposeCodeDef images zipped mapping ∧ !coverProductCodeDef byIndex C pairs omega images ∧
    !coverProductCodeDef descriptions C pairs self byIndex ∧ !definableSubsetsDef next S ∧
    !definableSubsetGraphDef decode C S ∧ !coverComposeCodeDef cover descriptions decode ∧ !kpair.dfn out next cover”

theorem successorCoverState_defines :
    ℒₛₑₜ-function₂[V] (successorCoverState : V → V → V) via successorCoverStateDef :=
  .mk fun v => by simp [successorCoverStateDef, successorCoverState, kpair.π₁.defined.iff,
    kpair.π₂.defined.iff, finiteSequenceListing_defines.iff, tupleUniverseValue_defines.iff,
    coverComposeCode_defines.iff, coverOrdinalCode_defines.iff, coverProductCode_defines.iff,
    zippedTupleGraph_defines.iff, tupleMapGraph_defines.iff, prod.defined.iff, kpair.defined.iff,
    definableSubsets_defines.iff, definableSubsetGraph_defines.iff, Matrix.comp_vecCons', Function.comp_def,
    Matrix.vec_single_eq_const]

theorem successorCoverState_spec {C pairs carrierTuples self omega S previous : V}
    (populated : IsNonempty C) (pairGraph : pairs ∈ (C ×ˢ C) ^ C) (pairOnto : range pairs = C ×ˢ C)
    (cTuples : CoverCode C (tupleUniverse C) carrierTuples) (cSelf : CoverCode C C self)
    (cOmega : CoverCode C (ω : V) omega) (pCover : CoverCode C S previous)
    (describes : ∀ y ∈ definableSubsets S, ∃ w ∈ C, IsFormulaWord w ∧ ∃ i ∈ lh w, ∃ args ∈ tupleUniverse S,
      nodeArity w i = SetTheory.succ (lh args) ∧ ∀ a ∈ S, a ∈ y ↔ Satisfies S w i (args ⁀' a)) :
    let next := successorCoverState (⟨C, pairs, carrierTuples, self, omega⟩ₖ : V) (⟨S, previous⟩ₖ : V)
    kpair.π₁ next = definableSubsets S ∧ CoverCode C (definableSubsets S) (kpair.π₂ next) := by
  let α := pCover.1.toOrdinal
  obtain ⟨δ, f, chart, chartOnto, exactChart⟩ := finiteSequenceListing_spec α
  have chartRead : finiteSequenceListing (tupleUniverse (kpair.π₁ previous)) = (⟨(δ : V), f⟩ₖ : V) := by
    rw [tupleUniverse_eq_histories]
    exact exactChart
  have targetEq : finiteSequences (α : V) = tupleUniverse (kpair.π₁ previous) := (tupleUniverse_eq_histories _).symm
  have ordinalTuples : CoverCode C (tupleUniverse (kpair.π₁ previous)) (coverComposeCode (coverOrdinalCode C (δ : V)) f) :=
    targetEq ▸ coverComposeCode_spec (coverOrdinalCode_spec C populated δ) chart chartOnto
  have mapping := tupleMapGraph_spec pCover.2.1 pCover.2.2
  have zipped := zippedTupleGraph_spec C (kpair.π₁ previous)
  have together := coverProductCode_spec pairGraph pairOnto cTuples ordinalTuples
  have throughZip := coverComposeCode_spec together zipped.1 zipped.2
  have tuples := coverComposeCode_spec throughZip mapping.1 mapping.2
  have describesCover := coverProductCode_spec pairGraph pairOnto cSelf
    (coverProductCode_spec pairGraph pairOnto cOmega tuples)
  have graph := definableSubsetGraph_spec (C := C) (S := S) describes
  constructor
  · simp only [successorCoverState, kpair.π₁_kpair]
  · simpa only [successorCoverState, kpair.π₁_kpair, kpair.π₂_kpair, chartRead] using
      coverComposeCode_spec describesCover graph.1 graph.2

end OpenTuring.SetTheory.RelativeHierarchy
