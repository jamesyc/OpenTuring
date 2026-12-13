module
public import OpenTuring.SetTheory.Coding.TupleHistories
public import OpenTuring.Theory.I0.Iteration.Ultrapower.ClassMap
public import OpenTuring.SetTheory.Classes.Coded.StageRecursion
public import OpenTuring.Theory.I0.Iteration.Ultrapower.ClassRestrictions

public section


open OpenTuring.SetTheory.Coding.FormulaWords (tupleUniverse_eq_histories)

open OpenTuring.SetTheory.Classes (RelativeConstructible class_mem relativeConstructibleStage stage_in_class stage_zero_of_transitive)

open OpenTuring.SetTheory.Recursion

open OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (TransitiveClass)
open OpenTuring.SetTheory.Graphs

open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint class_zf)

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory

open OpenTuring.SetTheory.Rank (cumulativeLevel)
open OpenTuring.SetTheory.Coding.FormulaWords (tupleUniverse)
open OpenTuring.SetTheory.Coding.SetAssignments (at_defines at_iff_mem_kpair)
open OpenTuring.SetTheory.Graphs (atDef)
open OpenTuring.SetTheory.RelativeHierarchy OpenTuring.SetTheory.RankStage
open OpenTuring.SetTheory.Graphs (coverSelfCode coverOrdinalCode coverBaseCode coverSelfCodeDef coverOrdinalCodeDef coverBaseCodeDef coverSelfCode_defines coverOrdinalCode_defines coverBaseCode_defines coverSelfCode_spec coverOrdinalCode_spec coverBaseCode_spec)
open OpenTuring.SetTheory.Choice (CoverCode)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The stage enumeration starts with charts uniquely described from
the carrier. Its fixed inputs contain no additional ordinal parameters. -/
def CanonicalStageInputs (C data first : V) : Prop :=
  ∃ pairs histories, CarrierSquareChart C pairs ∧ HistoryDecoderChart (⋃ˢ C) C (ω : V) histories ∧
    data = (⟨C, pairs, (⟨(ω : V),histories⟩ₖ : V), coverSelfCode C, coverOrdinalCode C (ω : V)⟩ₖ : V) ∧
    first = (⟨insert C C, coverBaseCode C⟩ₖ : V)

def canonicalStageInputsDef : SetTheorySemisentence 3 :=
  “C data first. ∃ N low pairs histories tupleCode self omega proj tail extras base baseCover,
    !isω N ∧ !sUnion.dfn low C ∧
    !carrierSquareChartDef C pairs ∧ !historyDecoderChartDef low C N histories ∧
    !kpair.dfn tupleCode N histories ∧ !coverSelfCodeDef self C ∧ !coverOrdinalCodeDef omega C N ∧
    !kpair.dfn proj self omega ∧ !kpair.dfn tail tupleCode proj ∧ !kpair.dfn extras pairs tail ∧ !kpair.dfn data C extras ∧
    !insert.dfn base C C ∧ !coverBaseCodeDef baseCover C ∧ !kpair.dfn first base baseCover”

theorem canonicalStageInputs_defines :
    ℒₛₑₜ-relation₃[V] CanonicalStageInputs via canonicalStageInputsDef :=
  .mk fun v => by simp [canonicalStageInputsDef, CanonicalStageInputs, ω.defined.iff, sUnion.defined.iff,
    carrierSquareChart_defines.iff, historyDecoderChart_defines.iff, kpair.defined.iff, coverSelfCode_defines.iff,
    coverOrdinalCode_defines.iff, insert.defined.iff, coverBaseCode_defines.iff, Matrix.comp_vecCons',
    Function.comp_def, Matrix.vec_single_eq_const]

theorem canonical_stage_inputs_unique {C data first data' first' : V}
    (one : CanonicalStageInputs C data first) (two : CanonicalStageInputs C data' first') : data = data' ∧ first = first' := by
  obtain ⟨p, h, pDef, hDef, d, b⟩ := one
  obtain ⟨p', h', pDef', hDef', d', b'⟩ := two
  rw [carrierSquareChart_unique pDef pDef', historyDecoderChart_unique hDef hDef'] at d
  exact ⟨d.trans d'.symm, b.trans b'.symm⟩

theorem Witness.canonical_stage_inputs {height κ W X U graph : V}
    (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal) :
    letI := class_zf X
    let C := basePoint X
    ∃ data first : ConstructiblePoint X, CanonicalStageInputs C data first ∧
      w.classMap data = data ∧ w.classMap first = first ∧ ∀ β : Ordinal V,
        let S : ConstructiblePoint X := ⟨relativeConstructibleStage X β.val, stage_in_class X β⟩
        let state := stageCoverAt (⟨β,OpenTuring.SetTheory.Classes.ordinal_in_class X β⟩ : ConstructiblePoint X) data first
        kpair.π₁ state = S ∧ CoverCode C S (kpair.π₂ state) := by
  letI := class_zf X
  let Point := ConstructiblePoint X
  let C := basePoint X
  let γ := w.heightOrdinal.toOrdinal
  obtain ⟨pairs, pairFn, pairOnto, pairChart⟩ := class_carrier_square_decoding C γ closed w.naturals_below_height w.carrier
  have rankIn : RelativeConstructible X (cumulativeLevel (γ.succ : V)) := w.carrier ▸ C.property
  obtain ⟨histories, historiesFn, historiesOnto, historyChart⟩ :=
    carrier_enumerates_finite_sequences_decoding γ closed w.naturals_below_height rankIn
  have rankName : (⟨cumulativeLevel (γ.succ : V), rankIn⟩ : Point) = C := Subtype.ext w.carrier.symm
  rw [rankName] at historiesFn historiesOnto historyChart
  let data : Point := ⟨C, pairs, (⟨(ω : Point),histories⟩ₖ : Point), coverSelfCode C, coverOrdinalCode C (ω : Point)⟩ₖ
  let first : Point := ⟨insert C C, coverBaseCode C⟩ₖ
  have canonical : CanonicalStageInputs C data first := ⟨pairs, histories, pairChart, historyChart, rfl, rfl⟩
  have moved := (SetTheoryMap.relation w.classMap_elementary canonicalStageInputs_defines ![C,data,first]).mp canonical
  change CanonicalStageInputs (w.classMap C) (w.classMap data) (w.classMap first) at moved
  rw [w.classMap_carrier] at moved
  obtain ⟨dataFixed, firstFixed⟩ := canonical_stage_inputs_unique moved canonical
  refine ⟨data, first, canonical, dataFixed, firstFixed, fun β => ?_⟩
  have inhabited : (∅ : V) ∈ C.val := by
    change (∅ : V) ∈ X
    rw [w.carrier]
    change (∅ : V) ∈ cumulativeLevel (γ.succ : V)
    rw [OpenTuring.SetTheory.Rank.level_succ γ, mem_power_iff]
    exact empty_subset _
  have populated : IsNonempty C := ⟨⟨∅, class_mem C.property inhabited⟩, inhabited⟩
  have tupleCover : CoverCode C (tupleUniverse C) (⟨(ω : Point),histories⟩ₖ : Point) := by
    rw [tupleUniverse_eq_histories]
    simp only [CoverCode, kpair.π₁_kpair, kpair.π₂_kpair]
    exact ⟨IsOrdinal.ω, historiesFn, historiesOnto⟩
  have transitive : IsTransitive X := w.carrier.symm ▸ OpenTuring.SetTheory.Rank.level_transitive γ.succ
  let initial : Point := ⟨relativeConstructibleStage X (∅ : V), stage_in_class X ⊥⟩
  have initialRead : initial = insert C C := by
    apply Subtype.ext
    change relativeConstructibleStage X (∅ : V) = (insert C C).val
    rw [stage_zero_of_transitive transitive, TransitiveClass.insert_val]; rfl
  have baseCover : CoverCode C initial (coverBaseCode C) := initialRead.symm ▸ coverBaseCode_spec C populated
  have determines := stage_cover_from_data C γ closed w.naturals_below_height w.carrier populated pairFn pairOnto
    tupleCover (coverSelfCode_spec C) (coverOrdinalCode_spec C populated (Ordinal.ω (V := Point))) baseCover β
  have firstRead : first = (⟨initial, coverBaseCode C⟩ₖ : Point) := by
    unfold first
    rw [initialRead]
  change kpair.π₁ (stageCoverAt _ data first) = _ ∧ CoverCode C _ (kpair.π₂ (stageCoverAt _ data first))
  rw [firstRead]
  have omegaRead : (Ordinal.ω (V := Point)).val = (ω : Point) := rfl
  have zeroRead : ((⊥ : Ordinal V) : V) = ∅ := rfl
  simpa only [data, initial, omegaRead, zeroRead] using determines

/-- Read the canonical chart using one carrier parameter and the two
ordinal indices. -/
def CanonicalStageRead (C index c i x : V) : Prop :=
  ∃ data first, CanonicalStageInputs C data first ∧
    (⟨(⟨c,i⟩ₖ : V),x⟩ₖ : V) ∈ kpair.π₂ (kpair.π₂ (stageCoverAt index data first))

def canonicalStageReadDef : SetTheorySemisentence 5 :=
  “C index c i x. ∃ data first state cover g p,
    !canonicalStageInputsDef C data first ∧ !stageCoverAtDef state index data first ∧
    !kpair.π₂.dfn cover state ∧ !kpair.π₂.dfn g cover ∧ !kpair.dfn p c i ∧ !atDef g p x”

theorem canonicalStageRead_defines : Defined (fun v : Fin 5 → V =>
    CanonicalStageRead (v 0) (v 1) (v 2) (v 3) (v 4)) canonicalStageReadDef :=
  .mk fun v => by simp [canonicalStageReadDef, CanonicalStageRead, canonicalStageInputs_defines.iff,
    stageCoverAt_defines.iff, kpair.π₂.defined.iff, kpair.defined.iff, OpenTuring.SetTheory.Coding.SetAssignments.at_defines.iff, at_iff_mem_kpair,
    Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

theorem Witness.canonical_stage_read_unique {height κ W X U graph : V}
    (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal) :
    letI := class_zf X
    ∀ {index c i x y : ConstructiblePoint X}, IsOrdinal index →
      CanonicalStageRead (basePoint X) index c i x → CanonicalStageRead (basePoint X) index c i y → x = y := by
  letI := class_zf X
  intro index c i x y ordinal one two
  let β := ((TransitiveClass.ordinal_iff index).mp ordinal).toOrdinal
  obtain ⟨data, first, normal, _, _, enumerates⟩ := w.canonical_stage_inputs closed
  obtain ⟨data₁, first₁, input₁, edge₁⟩ := one
  obtain ⟨data₂, first₂, input₂, edge₂⟩ := two
  obtain ⟨sameData₁, sameFirst₁⟩ := canonical_stage_inputs_unique input₁ normal
  obtain ⟨sameData₂, sameFirst₂⟩ := canonical_stage_inputs_unique input₂ normal
  rw [sameData₁, sameFirst₁] at edge₁
  rw [sameData₂, sameFirst₂] at edge₂
  have indexName : (⟨β,OpenTuring.SetTheory.Classes.ordinal_in_class X β⟩ : ConstructiblePoint X) = index := Subtype.ext rfl
  have cover := (enumerates β).2
  rw [indexName] at cover
  letI := IsFunction.of_mem cover.2.1
  exact IsFunction.unique edge₁ edge₂

/-- In the constructible model every element is determined by a
carrier element and two ordinal parameters using one fixed formula. -/
theorem Witness.constructible_elements_defined_by_ordinals {height κ W X U graph : V}
    (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal) :
    letI := class_zf X
    ∀ x : ConstructiblePoint X, ∃ index i : ConstructiblePoint X,
      IsOrdinal index ∧ IsOrdinal i ∧ ∃ c ∈ basePoint X,
        CanonicalStageRead (basePoint X) index c i x ∧
          ∀ y : ConstructiblePoint X, CanonicalStageRead (basePoint X) index c i y → y = x := by
  letI := class_zf X
  intro x
  let Point := ConstructiblePoint X
  let C := basePoint X
  obtain ⟨a, ordered, occurs⟩ := x.property
  let β := ordered.toOrdinal
  let index : Point := ⟨β,OpenTuring.SetTheory.Classes.ordinal_in_class X β⟩
  obtain ⟨data, first, canonical, _, _, enumerates⟩ := w.canonical_stage_inputs closed
  let state := stageCoverAt index data first
  let code := kpair.π₂ state
  let S : Point := ⟨relativeConstructibleStage X β.val, stage_in_class X β⟩
  have cover : CoverCode C S code := (enumerates β).2
  have xIn : x ∈ S := occurs
  obtain ⟨p, entry⟩ := mem_range_iff.mp (cover.2.2.symm ▸ xIn)
  obtain ⟨c, hc, i, hi, rfl⟩ := mem_prod_iff.mp (mem_of_mem_functions cover.2.1 entry).1
  refine ⟨index, i, (TransitiveClass.ordinal_iff index).mpr ordered, cover.1.of_mem hi,
    c, hc, ⟨data, first, canonical, entry⟩, fun y read => ?_⟩
  obtain ⟨otherData, otherFirst, other, hit⟩ := read
  obtain ⟨sameData, sameFirst⟩ := canonical_stage_inputs_unique other canonical
  rw [sameData, sameFirst] at hit
  letI := IsFunction.of_mem cover.2.1
  exact IsFunction.unique hit entry

end OpenTuring.Theory.I0.Iteration
