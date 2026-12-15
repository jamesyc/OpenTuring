module
public import OpenTuring.SetTheory.Choice.CodedOrdinalCover
public import OpenTuring.SetTheory.Coding.TupleHistories
public import OpenTuring.SetTheory.Graphs.FiniteTupleSurjection
public import OpenTuring.SetTheory.Order.FiniteSequenceOrder

/-! Uniform covers of finite tuples.  The carrier of a cover is independent
of the set whose tuples are enumerated. -/
@[expose] public section

namespace OpenTuring.SetTheory.Graphs

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Choice
open OpenTuring.SetTheory.Coding.FormulaWords
open OpenTuring.SetTheory.Collapse

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Lift a coded cover of a set to a coded cover of all its internally
finite tuples.  Both factors of an input tuple are enumerated internally. -/
noncomputable def coverTupleCode (C pairs carrierTuples previous : V) : V :=
  let α := kpair.π₁ previous
  let ordinalChart := finiteSequenceListing (tupleUniverse α)
  let ordinalTuples := coverComposeCode
    (coverOrdinalCode C (kpair.π₁ ordinalChart)) (kpair.π₂ ordinalChart)
  let together := coverProductCode C pairs carrierTuples ordinalTuples
  let zipped := coverComposeCode together (zippedTupleGraph C α)
  coverComposeCode zipped (tupleMapGraph (C ×ˢ α) (kpair.π₂ previous))

def coverTupleCodeDef : SetTheorySemisentence 5 :=
  “out C pairs ct previous. ∃ a map tuples chart len enum ordinal ordinalTuples
      together zipper zipped inputs mapping,
    !kpair.π₁.dfn a previous ∧ !kpair.π₂.dfn map previous ∧
    !tupleUniverseValueDef tuples a ∧ !finiteSequenceListingDef chart tuples ∧
    !kpair.π₁.dfn len chart ∧ !kpair.π₂.dfn enum chart ∧
    !coverOrdinalCodeDef ordinal C len ∧
    !coverComposeCodeDef ordinalTuples ordinal enum ∧
    !coverProductCodeDef together C pairs ct ordinalTuples ∧
    !zippedTupleGraphDef zipper C a ∧ !coverComposeCodeDef zipped together zipper ∧
    !prod.dfn inputs C a ∧ !tupleMapGraphDef mapping inputs map ∧
    !coverComposeCodeDef out zipped mapping”

theorem coverTupleCode_defines :
    ℒₛₑₜ-function₄[V] (coverTupleCode : V → V → V → V → V) via coverTupleCodeDef :=
  .mk fun v => by
    simp [coverTupleCodeDef, coverTupleCode, kpair.π₁.defined.iff,
      kpair.π₂.defined.iff, tupleUniverseValue_defines.iff,
      finiteSequenceListing_defines.iff, coverOrdinalCode_defines.iff,
      coverComposeCode_defines.iff, coverProductCode_defines.iff,
      zippedTupleGraph_defines.iff, prod.defined.iff, tupleMapGraph_defines.iff,
      Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

theorem coverTupleCode_definable :
    ℒₛₑₜ-function₄[V] (coverTupleCode : V → V → V → V → V) :=
  coverTupleCode_defines.to_definable

theorem coverTupleCode_spec {C pairs carrierTuples S previous : V}
    (populated : IsNonempty C) (pairGraph : pairs ∈ (C ×ˢ C) ^ C)
    (pairOnto : range pairs = C ×ˢ C)
    (cTuples : CoverCode C (tupleUniverse C) carrierTuples)
    (pCover : CoverCode C S previous) :
    CoverCode C (tupleUniverse S) (coverTupleCode C pairs carrierTuples previous) := by
  let α := pCover.1.toOrdinal
  obtain ⟨δ, f, chart, onto, exactChart⟩ := finiteSequenceListing_spec α
  have chartRead : finiteSequenceListing (tupleUniverse (kpair.π₁ previous)) =
      (⟨(δ : V), f⟩ₖ : V) := by
    rw [tupleUniverse_eq_histories]
    exact exactChart
  have targetEq : finiteSequences (α : V) = tupleUniverse (kpair.π₁ previous) :=
    (tupleUniverse_eq_histories _).symm
  have ordinalTuples : CoverCode C (tupleUniverse (kpair.π₁ previous))
      (coverComposeCode (coverOrdinalCode C (δ : V)) f) :=
    targetEq ▸ coverComposeCode_spec (coverOrdinalCode_spec C populated δ) chart onto
  have mapping := tupleMapGraph_spec pCover.2.1 pCover.2.2
  have zipped := zippedTupleGraph_spec C (kpair.π₁ previous)
  have together := coverProductCode_spec pairGraph pairOnto cTuples ordinalTuples
  have throughZip := coverComposeCode_spec together zipped.1 zipped.2
  simpa only [coverTupleCode, chartRead, kpair.π₁_kpair, kpair.π₂_kpair] using
    coverComposeCode_spec throughZip mapping.1 mapping.2

end OpenTuring.SetTheory.Graphs
