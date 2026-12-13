module
public import OpenTuring.SetTheory.Classes.Adjoin
public import OpenTuring.SetTheory.Classes.TransitiveClassRanks
public import OpenTuring.SetTheory.Rank.FoundationEmbedding
public import OpenTuring.SetTheory.Classes.EndEmbeddingElementarity
public import OpenTuring.Theory.I0.PowerRestriction

/-! Adjoining the restriction graph of a proper witness realizes the rank
embedding axiom when it preserves the constructible subsets of the carrier. -/
public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Coding.FormulaWords

open OpenTuring.SetTheory.Rank (cumulativeLevel)
open OpenTuring.SetTheory.Classes (ConstructiblePoint class_zf TransitiveClass)

namespace OpenTuring.Theory.I0
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Classes OpenTuring.SetTheory.Rank
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem Witness.rank_in_adjoined_restriction {height κ W X U g : V} (w : Witness height κ W X U g) :
    letI := class_zf X
    let C : ConstructiblePoint X := ⟨X, base_in_class X⟩
    let D := (℘ C).val
    ∃ h, Restricts X U D D h ∧
      ((∀ A ⊆ X, RelativeConstructible (extensionBase X h) A → RelativeConstructible X A) →
        (ExtendedPoint X h)↓[ℒₛₑₜ] ⊧ rankEmbeddingSentence) := by
  let := class_zf X
  let C : ConstructiblePoint X := ⟨X, base_in_class X⟩
  obtain ⟨h, restricts, elementary, inside, moved⟩ := w.restricts_class_power
  refine ⟨h, restricts, fun noNew => ?_⟩
  let B := extensionBase X h
  let := class_zf B
  let c : ExtendedPoint X h := ⟨X, extension_has_base X h⟩
  let graph : ExtendedPoint X h := ⟨h, extension_has_parameter X h⟩
  let γ := w.heightOrdinal.toOrdinal
  let a : ExtendedPoint X h := ⟨height, ordinal_in_class B γ⟩
  let δ := ((TransitiveClass.ordinal_iff a).mpr w.heightOrdinal).toOrdinal
  have next : δ.succ.val = (⟨γ.succ, ordinal_in_class B γ.succ⟩ : ExtendedPoint X h) :=
    Subtype.ext (TransitiveClass.succ_val a)
  have level : cumulativeLevel δ.succ.val = c := by
    apply Subtype.ext
    rw [next]
    exact (TransitiveClass.cumulativeLevel_val γ.succ (w.carrier ▸ c.property)
      (ordinal_in_class B) γ.succ le_rfl).trans w.carrier.symm
  have powerEq : (℘ C).val = (℘ c).val :=
    (TransitiveClass.power_eq_iff C.property c.property).mpr fun A sub =>
      ⟨extension_contains_class (w.carrier.symm ▸ OpenTuring.SetTheory.Rank.level_transitive γ.succ) h, noNew A sub⟩
  have toRank := models_rank_embedding_of_function (V := ExtendedPoint X h) δ (j := graph)
  rw [OpenTuring.SetTheory.Rank.level_succ δ.succ, level] at toRank
  apply toRank
  · exact (TransitiveClass.function_iff graph (℘ c) (℘ c)).mpr (powerEq ▸ restricts.1)
  · apply TransitiveClass.inclusion.reflect_preservesSatisfaction
    change PreservesSatisfaction (℘ c).val (℘ c).val h
    exact powerEq ▸ elementary
  · have hit : κ ∈ (℘ c).val := powerEq ▸ inside
    let k : ExtendedPoint X h := ⟨κ, class_mem (℘ c).property hit⟩
    exact ⟨k, hit, fun edge => moved ((TransitiveClass.entry_iff graph k k).mp edge)⟩

end OpenTuring.Theory.I0
