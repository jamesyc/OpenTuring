module
public import OpenTuring.SetTheory.Recursion.FoundationSemantics
public import OpenTuring.SetTheory.Graphs.BoundedRelation

/-! Construct set-coded functions and ordinal sequences from definable graphs. -/
@[expose] public section

namespace OpenTuring.SetTheory.Recursion

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

theorem seq_function_into {g Y : V} (seq : Seq g) (rangeIn : range g ⊆ Y) :
    g ∈ Y ^ lh g := by
  have graph := IsFunction.mem_function g (hf := seq.IsFunction)
  rw [seq.domain_eq] at graph
  exact mem_function_of_mem_function_of_subset graph rangeIn

theorem functionFromRelation {domain bound : V}
    {R : V → V → Prop} (defR : ℒₛₑₜ-relation R)
    (each : ∀ i ∈ domain, ∃! x, x ∈ bound ∧ R i x) :
    ∃ f ∈ bound ^ domain, ∀ i x, ⟨i,x⟩ₖ ∈ f ↔ i ∈ domain ∧ x ∈ bound ∧ R i x :=
  ⟨Graphs.boundedRelationGraph domain bound R defR,
    Graphs.boundedRelationGraph_function defR each, fun _ _ => Graphs.boundedRelationGraph_reads⟩

theorem sequenceFromRelation {length bound : V} (ordinal : IsOrdinal length)
    {R : V → V → Prop} (defR : ℒₛₑₜ-relation R)
    (each : ∀ i ∈ length, ∃! x, x ∈ bound ∧ R i x) :
    ∃ s, Seq s ∧ lh s = length ∧ range s ⊆ bound ∧ ∀ i ∈ length, R i (znth s i) := by
  obtain ⟨tuple, memFunction, entry⟩ := functionFromRelation defR each
  have domainEq := domain_eq_of_mem_function memFunction
  have sequence : Seq tuple := ⟨IsFunction.of_mem memFunction, length, domainEq, ordinal⟩
  have arity := sequence.lh_eq_of domainEq
  refine ⟨tuple, sequence, arity, fun x member => ?_, fun i inside => ?_⟩
  · obtain ⟨i, read⟩ := mem_range_iff.mp member
    exact ((entry i x).mp read).2.1
  · have index : i ∈ lh tuple := arity.symm ▸ inside
    exact ((entry i _).mp (sequence.znth index)).2.2

theorem sequenceFromFunction [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] {length : V} (ordinal : IsOrdinal length)
    (entry : V → V) (entryDef : ℒₛₑₜ-function₁ entry) :
    ∃ s, Seq s ∧ lh s = length ∧ ∀ i ∈ length, znth s i = entry i := by
  let values := repl entry entryDef length
  have graph : ℒₛₑₜ-relation (fun i z => z = entry i) := by definability
  have each (i : V) (hi : i ∈ length) : ∃! z, z ∈ values ∧ z = entry i :=
    ⟨entry i, ⟨(repl_spec entryDef).mpr ⟨i, hi, rfl⟩, rfl⟩, fun _ h => h.2⟩
  obtain ⟨s, seq, len, _, reads⟩ := sequenceFromRelation ordinal graph each
  exact ⟨s, seq, len, reads⟩

end OpenTuring.SetTheory.Recursion
