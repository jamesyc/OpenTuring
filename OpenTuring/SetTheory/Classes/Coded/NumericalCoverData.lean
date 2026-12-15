module
public import OpenTuring.SetTheory.Choice.SingletonCovers
public import OpenTuring.SetTheory.Classes.NumericFormulaWords

/-! Actual ordinal-cover data for normalized formula words. -/
@[expose] public section

namespace OpenTuring.SetTheory.RelativeHierarchy

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Classes OpenTuring.SetTheory.Graphs
open OpenTuring.SetTheory.Choice OpenTuring.SetTheory.Coding.FormulaWords

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The singleton carrier covers normalized formula words, itself, and
its finite tuples.  No well-order of an arbitrary powerset is used. -/
theorem numerical_cover_data :
    ∃ pairs ct wc cw : V,
      pairs ∈ ((1 : V) ×ˢ (1 : V)) ^ (1 : V) ∧
      range pairs = (1 : V) ×ˢ (1 : V) ∧
      CoverCode (1 : V) (tupleUniverse (1 : V)) ct ∧
      CoverCode (1 : V) (formulaRecordTuples V) wc ∧
      CoverCode (1 : V) (ω : V) cw := by
  obtain ⟨pairs, graph, onto⟩ := one_square_chart (V := V)
  obtain ⟨ct, tuples⟩ := one_tuple_cover (V := V)
  let cw := coverOrdinalCode (1 : V) (ω : V)
  have naturals : CoverCode (1 : V) (ω : V) cw :=
    coverOrdinalCode_spec 1 one_nonempty (Ordinal.ω (V := V))
  let records := coverProductCode (1 : V) pairs cw
    (coverProductCode (1 : V) pairs cw (coverProductCode (1 : V) pairs cw cw))
  have covered : CoverCode (1 : V)
      ((ω : V) ×ˢ ((ω : V) ×ˢ ((ω : V) ×ˢ (ω : V)))) records :=
    coverProductCode_spec graph onto naturals
      (coverProductCode_spec graph onto naturals (coverProductCode_spec graph onto naturals naturals))
  exact ⟨pairs, ct, coverTupleCode (1 : V) pairs ct records, cw, graph, onto, tuples,
    coverTupleCode_spec one_nonempty graph onto tuples covered, naturals⟩

end OpenTuring.SetTheory.RelativeHierarchy
