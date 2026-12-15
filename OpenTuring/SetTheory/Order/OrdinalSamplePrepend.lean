module
public import OpenTuring.SetTheory.Order.OrdinalSampleEnumeration
public import OpenTuring.SetTheory.Coding.SetSequencePrepend

/-! Prepending a smaller ordinal to an internally finite increasing
sample gives its actual canonical sequence. This identifies all entries
of the common tail when the smallest marker is changed. -/
@[expose] public section
namespace OpenTuring.SetTheory.Order.OrdinalSample
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.FormulaWords
open OpenTuring.OmegaInterpretation

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem natural_successors {first second : V}
    (firstNatural : first ∈ (ω : V)) (secondNatural : second ∈ (ω : V)) :
    succ first ∈ succ second ↔ first ∈ second := by
  refine ⟨fun earlier => ?_,omega_succ_lt_succ first second firstNatural secondNatural⟩
  let _ := IsOrdinal.nat firstNatural
  let _ := IsOrdinal.nat secondNatural
  rcases IsOrdinal.mem_trichotomy first second with before | same | after
  · exact before
  · exact (mem_irrefl (succ second) (same ▸ earlier)).elim
  · exact (mem_asymm earlier (omega_succ_lt_succ _ _ secondNatural firstNatural after)).elim

theorem Enumerates.prepend {length sample tail first result : V}
    (enumeration : Enumerates length sample tail) (natural : length ∈ (ω : V))
    (firstOrdinal : IsOrdinal first) (below : ∀ object ∈ sample, first ∈ object)
    (prepended : Prepends first tail result) :
    Enumerates (succ length) (insert first sample) result := by
  have lengthEq : lh result = succ length := prepended.length.trans (congrArg succ enumeration.length_eq)
  have readTail (i : V) (inside : i ∈ length) : znth result (succ i) = znth tail i :=
    prepended.tail i (enumeration.length_eq.symm ▸ inside)
  have indexNatural {i : V} (inside : i ∈ length) : i ∈ (ω : V) :=
    IsTransitive.ω.mem_trans inside natural
  have nextIn {i : V} (inside : i ∈ length) : succ i ∈ lh result :=
    lengthEq.symm ▸ omega_succ_lt_succ _ _ (indexNatural inside) natural inside
  have ordinals : ∀ object ∈ insert first sample, IsOrdinal object := by
    intro object member
    rcases mem_insert.mp member with same | old
    · exact same ▸ firstOrdinal
    · exact enumeration.ordinals object old
  refine ⟨prepended.sequence,lengthEq,?_,ordinals,?_⟩
  · apply mem_ext_iff.mpr
    intro object
    constructor
    · intro member
      obtain ⟨index,edge⟩ := mem_range_iff.mp member
      have inside : index ∈ succ length := lengthEq ▸ prepended.sequence.lt_lh_of_mem edge
      have value := prepended.sequence.znth_eq_of_mem edge
      rcases (cases_mem_succ_nat natural).2 index inside with atHead | ⟨i,iIn,atTail⟩
      · exact mem_insert.mpr (.inl (value.symm.trans (atHead ▸ prepended.head)))
      · rw [atTail,readTail i iIn] at value
        exact mem_insert.mpr (.inr (value ▸ enumeration.value_mem iIn))
    · intro member
      rcases mem_insert.mp member with same | old
      · subst object
        have headEntry := prepended.sequence.znth (lengthEq.symm ▸ (cases_mem_succ_nat natural).1)
        rw [prepended.head] at headEntry
        exact mem_range_of_kpair_mem headEntry
      · obtain ⟨i,iIn,read⟩ := enumeration.preimage old
        have edge := prepended.sequence.znth (nextIn iIn)
        rw [readTail i iIn,read] at edge
        exact mem_range_of_kpair_mem edge
  · intro i iIn j jIn
    rcases (cases_mem_succ_nat natural).2 i iIn with atHead | ⟨a,aIn,atTail⟩
    · subst i
      rcases (cases_mem_succ_nat natural).2 j jIn with atHead | ⟨b,bIn,atTail⟩
      · subst j
        rw [prepended.head]
        simp only [mem_irrefl]
      · subst j
        rw [prepended.head,readTail b bIn]
        exact iff_of_true (cases_mem_succ_nat (indexNatural bIn)).1 (below _ (enumeration.value_mem bIn))
    · subst i
      rcases (cases_mem_succ_nat natural).2 j jIn with atHead | ⟨b,bIn,atTail⟩
      · subst j
        rw [prepended.head,readTail a aIn]
        exact iff_of_false (by simp [zero_def]) (mem_asymm (below _ (enumeration.value_mem aIn)))
      · subst j
        rw [readTail a aIn,readTail b bIn,natural_successors (indexNatural aIn) (indexNatural bIn)]
        exact enumeration.increasing a aIn b bIn

theorem enumerate_prepends (order : DefinableGlobalWellOrder V)
    {length sample tail first : V} (enumeration : Enumerates length sample tail)
    (natural : length ∈ (ω : V)) (firstOrdinal : IsOrdinal first)
    (below : ∀ object ∈ sample, first ∈ object) :
    Prepends first tail (enumerate order (succ length) (insert first sample)) := by
  obtain ⟨result,prepended⟩ := prepends_exists first tail (enumeration.length_eq.symm ▸ natural)
  have same := enumerate_eq order (enumeration.prepend natural firstOrdinal below prepended)
  exact same.symm ▸ prepended

end OpenTuring.SetTheory.Order.OrdinalSample
