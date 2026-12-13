module
public import OpenTuring.SetTheory.Coding.TupleHistories
public import OpenTuring.Theory.I0.Iteration.Hulls.FixedHullClass

public section


open OpenTuring.SetTheory.Coding.FormulaWords (tupleUniverse_eq_histories)

open OpenTuring.SetTheory.Classes (RelativeConstructible)

open OpenTuring.SetTheory.Recursion

open OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint class_zf TransitiveClass)

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory

open OpenTuring.SetTheory.Rank (cumulativeLevel)
open OpenTuring.SetTheory.Coding.SetAssignments (at_defines at_iff_mem_kpair)
open OpenTuring.SetTheory.Graphs (atDef)
open OpenTuring.SetTheory.Coding.FormulaWords (tupleUniverse)
open OpenTuring.SetTheory.RelativeHierarchy OpenTuring.SetTheory.RankStage
open OpenTuring.SetTheory.Graphs (functionGraphOver functionGraphOver_function functionGraphOver_apply mem_functionGraphOver tupleMapGraph tupleMapGraphDef tupleMapGraph_defines tupleMapGraph_spec)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private noncomputable def hullParameterValue (C p key : V) : V := by
  classical
  exact if kpair.π₂ key = 0 then kpair.π₁ key else if kpair.π₂ key = 1 then C else p

private def hullParameterValueDef : SetTheorySemisentence 4 :=
  “out C p key. ∃ a i zero one, !kpair.π₁.dfn a key ∧ !kpair.π₂.dfn i key ∧
    !isEmpty zero ∧ !succ.dfn one zero ∧
    ((i = zero ∧ out = a) ∨ (i ≠ zero ∧ i = one ∧ out = C) ∨ (i ≠ zero ∧ i ≠ one ∧ out = p))”

private theorem hullParameterValue_defines :
    ℒₛₑₜ-function₃[V] (hullParameterValue : V → V → V → V) via hullParameterValueDef := by
  classical
  have empty : Defined (fun v : Fin 1 → V => v 0 = ∅) isEmpty :=
    .mk fun v => by simpa [isEmpty, SetTheory.IsEmpty] using (isEmpty_iff_eq_empty (x := v 0))
  have one : SetTheory.succ (∅ : V) = (1 : V) := rfl
  have oneNotEmpty : (1 : V) ≠ ∅ := by simpa only [zero_def] using (SetTheory.one_ne_zero : (1 : V) ≠ 0)
  have oneInhabited := ne_empty_iff_isNonempty.mp oneNotEmpty
  refine .mk fun v => ?_
  change hullParameterValueDef.Evalb v ↔ v 0 = hullParameterValue (v 1) (v 2) (v 3)
  by_cases zero : kpair.π₂ (v 3) = (0 : V)
  · rw [hullParameterValue, ite_eq_left zero]
    have emptyTag : kpair.π₂ (v 3) = ∅ := by simpa only [zero_def] using zero
    simp [hullParameterValueDef, kpair.π₁.defined.iff, kpair.π₂.defined.iff, empty.iff, succ.defined.iff,
      one, emptyTag, Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]
  · rw [hullParameterValue, ite_eq_right zero]
    have emptyTag : kpair.π₂ (v 3) ≠ ∅ := by simpa only [zero_def] using zero
    have inhabited := ne_empty_iff_isNonempty.mp emptyTag
    by_cases yes : kpair.π₂ (v 3) = (1 : V)
    · rw [ite_eq_left yes]
      simp [hullParameterValueDef, kpair.π₁.defined.iff, kpair.π₂.defined.iff, empty.iff, succ.defined.iff,
        one, oneNotEmpty, oneInhabited, yes, Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]
    · rw [ite_eq_right yes]
      simp [hullParameterValueDef, kpair.π₁.defined.iff, kpair.π₂.defined.iff, empty.iff, succ.defined.iff,
        one, emptyTag, inhabited, yes, Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

/-- Decode one carrier element as a member of the parameter set of a hull. -/
def HullParameterChart (C p g : V) : Prop :=
  ∃ square, CarrierSquareChart C square ∧ ∀ e, e ∈ g ↔ ∃ c ∈ C,
    e = (⟨c, hullParameterValue C p (value square c)⟩ₖ : V)

def hullParameterChartDef : SetTheorySemisentence 3 :=
  “C p g. ∃ square, !carrierSquareChartDef C square ∧ ∀ e, e ∈ g ↔ ∃ c ∈ C, ∃ key y,
    !value.dfn key square c ∧ !hullParameterValueDef y C p key ∧ !kpair.dfn e c y”

theorem hullParameterChart_defines : ℒₛₑₜ-relation₃[V] HullParameterChart via hullParameterChartDef :=
  .mk fun v => by simp [hullParameterChartDef, HullParameterChart, carrierSquareChart_defines.iff,
    hullParameterValue_defines.iff, value.defined.iff, kpair.defined.iff, Matrix.comp_vecCons', Function.comp_def,
    Matrix.vec_single_eq_const]

theorem hullParameterChart_unique {C p g h : V} (left : HullParameterChart C p g) (right : HullParameterChart C p h) : g = h := by
  obtain ⟨f, fc, first⟩ := left
  obtain ⟨j, jc, second⟩ := right
  rw [carrierSquareChart_unique fc jc] at first
  exact mem_ext_iff.mpr fun e => (first e).trans (second e).symm

theorem Witness.hull_parameter_chart {height κ W X U graph : V}
    (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal) :
    letI := class_zf X
    let C := basePoint X
    ∀ p : ConstructiblePoint X, ∃ g ∈ insert p (insert C C) ^ C,
      range g = insert p (insert C C) ∧ HullParameterChart C p g := by
  letI := class_zf X
  let Point := ConstructiblePoint X
  let C := basePoint X
  dsimp only
  intro p
  let D := insert p (insert C C)
  let γ := w.heightOrdinal.toOrdinal
  have naturals : (ω : Point) ⊆ C := by
    intro a ha
    have finite : a.val ∈ (ω : V) := (TransitiveClass.omega_val (P := RelativeConstructible X) TransitiveClass.ContainsOmega.omega_mem) ▸ (show a.val ∈ (ω : Point).val from ha)
    change a.val ∈ X
    have level : a.val ∈ cumulativeLevel (γ.succ : V) :=
      OpenTuring.SetTheory.Rank.cumulativeLevel_mono (le_of_lt γ.lt_succ) _ (w.naturals_below_height _ finite)
    exact (congrArg (fun D : V => a.val ∈ D) w.carrier).mpr level
  have zeroIn : (0 : Point) ∈ C := naturals _ zero_mem_ω
  have oneIn : (1 : Point) ∈ C := naturals _ (ofNat_mem_ω 1)
  have twoIn : (2 : Point) ∈ C := naturals _ (ofNat_mem_ω 2)
  have twoZero : (2 : Point) ≠ 0 := fun equal =>
    (by decide : (2 : Nat) ≠ 0) (OpenTuring.OmegaInterpretation.ofNat_injective (V := Point) equal)
  have twoOne : (2 : Point) ≠ 1 := fun equal =>
    (by decide : (2 : Nat) ≠ 1) (OpenTuring.OmegaInterpretation.ofNat_injective (V := Point) equal)
  obtain ⟨square, fn, onto, chart⟩ := class_carrier_square_decoding C γ closed w.naturals_below_height w.carrier
  let F (c : Point) := hullParameterValue C p (value square c)
  have defined : ℒₛₑₜ-function₁[Point] F := by
    letI := (hullParameterValue_defines (V := Point)).to_definable
    unfold F
    definability
  let g := functionGraphOver C F defined
  have output (c : Point) (hc : c ∈ C) : F c ∈ D := by
    letI := IsFunction.of_mem fn
    obtain ⟨y, hy, entry⟩ := exists_of_mem_function fn c hc
    have reads := OpenTuring.SetTheory.Graphs.value_of_entry entry
    unfold F
    rw [reads]
    obtain ⟨a, ha, tag, _, rfl⟩ := mem_prod_iff.mp hy
    by_cases zero : tag = (0 : Point)
    · have value : hullParameterValue C p (⟨a,tag⟩ₖ : Point) = a := by simp [hullParameterValue, zero]
      exact value.symm ▸ mem_insert.mpr (.inr (mem_insert.mpr (.inr ha)))
    · by_cases one : tag = (1 : Point)
      · have value : hullParameterValue C p (⟨a,tag⟩ₖ : Point) = C := by simp [hullParameterValue, one]
        exact value.symm ▸ mem_insert.mpr (.inr (mem_insert.mpr (.inl rfl)))
      · have value : hullParameterValue C p (⟨a,tag⟩ₖ : Point) = p := by simp [hullParameterValue, zero, one]
        exact value.symm ▸ mem_insert.mpr (.inl rfl)
  have function : g ∈ D ^ C := functionGraphOver_function _ _ _ _ output
  have reports (carrier tag : Point) (inside : carrier ∈ C) (slot : tag ∈ C) :
      hullParameterValue C p (⟨carrier,tag⟩ₖ : Point) ∈ range g := by
    have inSquare : (⟨carrier,tag⟩ₖ : Point) ∈ (C ×ˢ C) := mem_prod_iff.mpr ⟨carrier, inside, tag, slot, rfl⟩
    obtain ⟨c, entry⟩ := mem_range_iff.mp (onto.symm ▸ inSquare)
    letI := IsFunction.of_mem fn
    have reads : hullParameterValue C p (⟨carrier,tag⟩ₖ : Point) = F c := by
      unfold F
      rw [OpenTuring.SetTheory.Graphs.value_of_entry entry]
    exact mem_range_of_kpair_mem ((functionGraphOver_apply _ F defined c _).mpr ⟨(mem_of_mem_functions fn entry).1, reads⟩)
  refine ⟨g, function, mem_ext_iff.mpr (fun y => ?_), square, chart, fun e => mem_functionGraphOver _ _ _ e⟩
  constructor
  · intro inside
    obtain ⟨_, entry⟩ := mem_range_iff.mp inside
    exact (mem_of_mem_functions function entry).2
  · intro inside
    change y ∈ insert p (insert C C) at inside
    rcases mem_insert.mp inside with eq | inside
    · subst y
      simpa [hullParameterValue, twoZero, twoOne] using reports 0 2 zeroIn twoIn
    · rcases mem_insert.mp inside with eq | inside
      · subst y
        simpa [hullParameterValue, SetTheory.one_ne_zero] using reports 0 1 zeroIn oneIn
      · simpa [hullParameterValue] using reports y 0 inside zeroIn

/-- A parameter tuple is decoded first as a carrier-valued history
and then through the hull's parameter chart. -/
def HullTupleRead (C p code n args : V) : Prop :=
  ∃ histories chart before, HistoryDecoderChart (⋃ˢ C) C (ω : V) histories ∧ HullParameterChart C p chart ∧
    (⟨(⟨code,n⟩ₖ : V),before⟩ₖ : V) ∈ histories ∧ (⟨before,args⟩ₖ : V) ∈ tupleMapGraph C chart

def hullTupleReadDef : SetTheorySemisentence 5 :=
  “C p code n args. ∃ low N histories chart before key map,
    !sUnion.dfn low C ∧ !isω N ∧ !historyDecoderChartDef low C N histories ∧ !hullParameterChartDef C p chart ∧
    !kpair.dfn key code n ∧ !atDef histories key before ∧ !tupleMapGraphDef map C chart ∧ !atDef map before args”

theorem hullTupleRead_defines : Defined (fun v : Fin 5 → V =>
    HullTupleRead (v 0) (v 1) (v 2) (v 3) (v 4)) hullTupleReadDef :=
  .mk fun v => by simp [hullTupleReadDef, HullTupleRead, sUnion.defined.iff, ω.defined.iff,
    historyDecoderChart_defines.iff, hullParameterChart_defines.iff, kpair.defined.iff, OpenTuring.SetTheory.Coding.SetAssignments.at_defines.iff,
    at_iff_mem_kpair, tupleMapGraph_defines.iff, Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

/-- Every internal hull-parameter tuple has a unique reading from
one carrier element and a natural number. -/
theorem Witness.hull_tuple_descriptions {height κ W X U graph : V}
    (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal) :
    letI := class_zf X
    let C := basePoint X
    ∀ p args : ConstructiblePoint X, args ∈ tupleUniverse (insert p (insert C C)) →
      ∃ code ∈ C, ∃ n ∈ (ω : ConstructiblePoint X), HullTupleRead C p code n args ∧
        ∀ other, HullTupleRead C p code n other → other = args := by
  letI := class_zf X
  let Point := ConstructiblePoint X
  let C := basePoint X
  dsimp only
  intro p args inside
  obtain ⟨chart, function, onto, canonical⟩ := w.hull_parameter_chart closed p
  obtain ⟨maps, mapsOnto⟩ := tupleMapGraph_spec function onto
  obtain ⟨before, entry⟩ := mem_range_iff.mp (mapsOnto.symm ▸ inside)
  have beforeIn : before ∈ tupleUniverse C := (mem_of_mem_functions maps entry).1
  have rank : RelativeConstructible X (cumulativeLevel (w.heightOrdinal.toOrdinal.succ : V)) := w.carrier ▸ C.property
  obtain ⟨histories, histFn, histOnto, histCanonical⟩ :=
    carrier_enumerates_finite_sequences_decoding w.heightOrdinal.toOrdinal closed w.naturals_below_height rank
  have reads : (⟨cumulativeLevel (w.heightOrdinal.toOrdinal.succ : V),rank⟩ : Point) = C := Subtype.ext w.carrier.symm
  rw [reads] at histFn histOnto histCanonical
  have prior : before ∈ OpenTuring.SetTheory.Graphs.historySpace (ω : Point) C := tupleUniverse_eq_histories C ▸ beforeIn
  obtain ⟨key, recovers⟩ := mem_range_iff.mp (histOnto.symm ▸ prior)
  obtain ⟨code, hc, n, hn, rfl⟩ := mem_prod_iff.mp (mem_of_mem_functions histFn recovers).1
  refine ⟨code, hc, n, hn, ⟨histories, chart, before, histCanonical, canonical, recovers, entry⟩, ?_⟩
  intro other desc
  obtain ⟨differentHist, differentChart, prior, histRead, chartRead, hit, value⟩ := desc
  rw [historyDecoderChart_unique histRead histCanonical] at hit
  rw [hullParameterChart_unique chartRead canonical] at value
  letI := IsFunction.of_mem histFn
  letI := IsFunction.of_mem maps
  rw [IsFunction.unique hit recovers] at value
  exact IsFunction.unique value entry

end OpenTuring.Theory.I0.Iteration
