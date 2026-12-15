module
public import OpenTuring.SetTheory.Order.OrdinalSampleEnumeration
public import OpenTuring.SetTheory.Recursion.FoundationSequenceConcat

/-! Increasing concatenation of two internally finite ordinal samples.
The appended sequence keeps both blocks of entries, and agrees with the
canonical enumeration of their union when every left entry is smaller. -/
@[expose] public section
namespace OpenTuring.SetTheory.Order.OrdinalSample
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Recursion
open OpenTuring.OmegaInterpretation

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem shifted_indices {base first second : V}
    (baseNatural : base ∈ (ω : V)) (firstNatural : first ∈ (ω : V))
    (secondNatural : second ∈ (ω : V)) :
    add base first ∈ add base second ↔ first ∈ second := by
  refine ⟨fun before => ?_,add_lt_add_left first second base firstNatural secondNatural baseNatural⟩
  let _ := IsOrdinal.nat firstNatural
  let _ := IsOrdinal.nat secondNatural
  rcases IsOrdinal.mem_trichotomy first second with less | same | greater
  · exact less
  · exact (mem_irrefl (add base second) (same ▸ before)).elim
  · exact (mem_asymm before
      (add_lt_add_left second first base secondNatural firstNatural baseNatural greater)).elim

theorem Enumerates.concat {leftLength rightLength leftSample rightSample left right result : V}
    (one : Enumerates leftLength leftSample left)
    (two : Enumerates rightLength rightSample right)
    (leftNatural : leftLength ∈ (ω : V)) (rightNatural : rightLength ∈ (ω : V))
    (separated : ∀ x ∈ leftSample, ∀ y ∈ rightSample, x ∈ y)
    (joined : AppendedSetPrefix left right (lh right) result) :
    Enumerates (add leftLength rightLength) (leftSample ∪ rightSample) result := by
  have leftFinite : lh left ∈ (ω : V) := one.length_eq.symm ▸ leftNatural
  have rightFinite : lh right ∈ (ω : V) := two.length_eq.symm ▸ rightNatural
  have readLeft (i : V) (inside : i ∈ leftLength) : znth result i = znth left i :=
    joined.first i (one.length_eq.symm ▸ inside)
  have readRight (i : V) (inside : i ∈ rightLength) :
      znth result (add leftLength i) = znth right i := by
    simpa only [one.length_eq] using joined.last i (two.length_eq.symm ▸ inside)
  refine ⟨joined.sequence,?_,?_,?_,?_⟩
  · simpa only [one.length_eq,two.length_eq] using joined.length
  · simpa only [one.range_eq,two.range_eq] using joined.range one.seq two.seq leftFinite rightFinite
  · intro object member
    rcases mem_union_iff.mp member with first | second
    · exact one.ordinals object first
    · exact two.ordinals object second
  · intro i iIn j jIn
    rcases add_interval leftLength rightLength rightNatural i iIn with atLeft | ⟨a,aIn,atRight⟩
    · rcases add_interval leftLength rightLength rightNatural j jIn with atLeft' | ⟨b,bIn,atRight'⟩
      · rw [readLeft i atLeft,readLeft j atLeft']
        exact one.increasing i atLeft j atLeft'
      · subst j
        rw [readLeft i atLeft,readRight b bIn]
        exact iff_of_true
          (subset_add leftLength b (IsTransitive.ω.mem_trans bIn rightNatural) i atLeft)
          (separated _ (one.value_mem atLeft) _ (two.value_mem bIn))
    · subst i
      rcases add_interval leftLength rightLength rightNatural j jIn with atLeft | ⟨b,bIn,atRight⟩
      · rw [readRight a aIn,readLeft j atLeft]
        exact iff_of_false
          (mem_asymm (subset_add leftLength a (IsTransitive.ω.mem_trans aIn rightNatural) j atLeft))
          (mem_asymm (separated _ (one.value_mem atLeft) _ (two.value_mem aIn)))
      · subst j
        rw [readRight a aIn,readRight b bIn,
          shifted_indices leftNatural (IsTransitive.ω.mem_trans aIn rightNatural)
            (IsTransitive.ω.mem_trans bIn rightNatural)]
        exact two.increasing a aIn b bIn

theorem enumerate_appends (order : DefinableGlobalWellOrder V)
    {leftLength rightLength leftSample rightSample left right : V}
    (one : Enumerates leftLength leftSample left)
    (two : Enumerates rightLength rightSample right)
    (leftNatural : leftLength ∈ (ω : V)) (rightNatural : rightLength ∈ (ω : V))
    (separated : ∀ x ∈ leftSample, ∀ y ∈ rightSample, x ∈ y) :
    AppendedSetPrefix left right (lh right)
      (enumerate order (add leftLength rightLength) (leftSample ∪ rightSample)) := by
  obtain ⟨result,joined⟩ := appendedSetPrefix_exists one.seq (one.length_eq.symm ▸ leftNatural)
    right (lh right) (two.length_eq.symm ▸ rightNatural)
  have same := enumerate_eq order (one.concat two leftNatural rightNatural separated joined)
  exact same.symm ▸ joined

theorem enumerate_concat_first (order : DefinableGlobalWellOrder V)
    {leftLength rightLength leftSample rightSample left right i : V}
    (one : Enumerates leftLength leftSample left)
    (two : Enumerates rightLength rightSample right)
    (leftNatural : leftLength ∈ (ω : V)) (rightNatural : rightLength ∈ (ω : V))
    (separated : ∀ x ∈ leftSample, ∀ y ∈ rightSample, x ∈ y) (inside : i ∈ leftLength) :
    znth (enumerate order (add leftLength rightLength) (leftSample ∪ rightSample)) i = znth left i :=
  (enumerate_appends order one two leftNatural rightNatural separated).first i
    (one.length_eq.symm ▸ inside)

theorem enumerate_concat_last (order : DefinableGlobalWellOrder V)
    {leftLength rightLength leftSample rightSample left right i : V}
    (one : Enumerates leftLength leftSample left)
    (two : Enumerates rightLength rightSample right)
    (leftNatural : leftLength ∈ (ω : V)) (rightNatural : rightLength ∈ (ω : V))
    (separated : ∀ x ∈ leftSample, ∀ y ∈ rightSample, x ∈ y) (inside : i ∈ rightLength) :
    znth (enumerate order (add leftLength rightLength) (leftSample ∪ rightSample))
      (add leftLength i) = znth right i := by
  simpa only [one.length_eq] using
    (enumerate_appends order one two leftNatural rightNatural separated).last i
      (two.length_eq.symm ▸ inside)

end OpenTuring.SetTheory.Order.OrdinalSample
