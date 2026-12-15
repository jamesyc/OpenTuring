module
public import OpenTuring.SetTheory.Order.FinitePowers
public import OpenTuring.SetTheory.Classes.NumericFormulaWords
public import OpenTuring.SetTheory.Classes.Coded.StageEnumeration

/-! Cardinal bounds on constructible stages from actual numerical
formula descriptors, finite tuples, and internally represented unions. -/
@[expose] public section

namespace OpenTuring.SetTheory.Classes

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs
open OpenTuring.SetTheory.RelativeHierarchy OpenTuring.SetTheory.Coding.FormulaWords

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable (order : DefinableGlobalWellOrder V)

include order

theorem formulaRecordTuples_cardLE {k : V} (ordinal : IsOrdinal k) (infinite : (ω : V) ⊆ k) :
    formulaRecordTuples V ≤# k := by
  have omegaBound : (ω : V) ≤# k := cardLE_of_subset infinite
  have square := (infinite_ordinal_square ordinal infinite).le
  have twice : ((ω : V) ×ˢ (ω : V)) ≤# k := (cardLE_prod omegaBound omegaBound).trans square
  have thrice : ((ω : V) ×ˢ ((ω : V) ×ˢ (ω : V))) ≤# k :=
    (cardLE_prod omegaBound twice).trans square
  exact order.tupleUniverse_of_cardLE ordinal infinite ((cardLE_prod omegaBound thrice).trans square)

theorem definableSubsets_cardLE {S k : V} (ordinal : IsOrdinal k) (infinite : (ω : V) ⊆ k)
    (bound : S ≤# k) : definableSubsets S ≤# k := by
  have words := formulaRecordTuples_cardLE order ordinal infinite
  have tuples := order.tupleUniverse_of_cardLE ordinal infinite bound
  have square := (infinite_ordinal_square ordinal infinite).le
  have inputs : (formulaRecordTuples V ×ˢ ((ω : V) ×ˢ tupleUniverse S)) ≤# k :=
    (cardLE_prod words ((cardLE_prod (cardLE_of_subset infinite) tuples).trans square)).trans square
  have describes := fun y (hy : y ∈ definableSubsets S) =>
    descriptors_of_record_tuples (subset_refl (formulaRecordTuples V)) hy
  obtain ⟨function, onto⟩ := definableSubsetGraph_spec describes
  exact (onto ▸ order.range_cardLE_domain function).trans inputs

/-- An infinite model ordinal bounding the index also bounds the
cardinality of the corresponding ordinary constructible stage. -/
theorem constructibleStage_cardLE {k : V} (ordinal : IsOrdinal k) (infinite : (ω : V) ⊆ k)
    (a : Ordinal V) (indexBound : (a : V) ⊆ k) :
    relativeConstructibleStage (∅ : V) (a : V) ≤# k := by
  let P (a : V) := a ⊆ k → relativeConstructibleStage (∅ : V) a ≤# k
  have stageDef := (relativeConstructibleStage_defines (V := V)).to_definable
  have defined : ℒₛₑₜ-predicate[V] P := by unfold P; definability
  have all : ∀ a : Ordinal V, P a := by
    apply transfinite_induction P defined
    intro a previous included
    by_cases zero : (a : V) = ∅
    · have initial : relativeConstructibleStage (∅ : V) (∅ : V) = ({∅} : V) := by
        rw [stage_zero_of_transitive (inferInstance : IsTransitive (∅ : V))]
        simp
      rw [zero, initial]
      apply cardLE_of_definable (fun _ : V => (∅ : V)) (by definability)
      · exact fun _ _ => infinite ∅ empty_mem_ω
      · exact fun x hx y hy _ => (mem_singleton_iff.mp hx).trans (mem_singleton_iff.mp hy).symm
    by_cases next : (a : V) = SetTheory.succ (⋃ˢ (a : V))
    · have priorIn : (⋃ˢ (a : V)) ∈ (a : V) :=
        (congrArg (fun t : V => (⋃ˢ (a : V)) ∈ t) next).mpr (mem_succ_self _)
      let b := (a.ordinal.of_mem priorIn).toOrdinal
      have below : (b : V) ⊆ k := subset_trans (a.ordinal.transitive _ priorIn) included
      have prior := previous b priorIn below
      have shape : relativeConstructibleStage (∅ : V) (a : V) =
          definableSubsets (relativeConstructibleStage (∅ : V) (b : V)) :=
        (congrArg (relativeConstructibleStage (∅ : V)) next).trans (stage_successor (∅ : V) b)
      rw [shape]
      exact definableSubsets_cardLE order ordinal infinite prior
    · let levels := repl (relativeConstructibleStage (∅ : V)) (by definability) (a : V)
      have joined : relativeConstructibleStage (∅ : V) (a : V) = ⋃ˢ levels := by
        apply mem_ext_iff.mpr
        intro x
        rw [mem_stage_limit (∅ : V) a zero next, mem_sUnion_iff]
        constructor
        · rintro ⟨b, bIn, present⟩
          exact ⟨relativeConstructibleStage (∅ : V) b, (repl_spec _).mpr ⟨b, bIn, rfl⟩, present⟩
        · rintro ⟨stage, inLevels, present⟩
          obtain ⟨b, bIn, rfl⟩ := (repl_spec _).mp inLevels
          exact ⟨b, bIn, present⟩
      rw [joined]
      apply order.union_cardLE ordinal infinite
      · exact (order.repl_cardLE (relativeConstructibleStage (∅ : V)) (by definability) (a : V)).trans
          (cardLE_of_subset included)
      · intro stage inLevels
        obtain ⟨b, bIn, rfl⟩ := (repl_spec _).mp inLevels
        exact previous (a.ordinal.of_mem bIn).toOrdinal bIn
          (subset_trans (a.ordinal.transitive b bIn) included)
  exact all a indexBound

theorem constructibleStage_small {height a : V} (heightOrdinal : IsOrdinal height)
    (uncountable : (ω : V) ∈ height) (index : a ∈ height) :
    ∃ bound ∈ height, IsOrdinal bound ∧ (ω : V) ⊆ bound ∧
      relativeConstructibleStage (∅ : V) a ≤# bound := by
  have aOrdinal := heightOrdinal.of_mem index
  rcases le_total aOrdinal.toOrdinal (Ordinal.ω (V := V)) with small | large
  · exact ⟨ω, uncountable, inferInstance, subset_refl _,
      constructibleStage_cardLE order (inferInstance : IsOrdinal (ω : V)) (subset_refl _)
        aOrdinal.toOrdinal small⟩
  · exact ⟨a, index, aOrdinal, large,
      constructibleStage_cardLE order aOrdinal large aOrdinal.toOrdinal (subset_refl _)⟩

end OpenTuring.SetTheory.Classes
