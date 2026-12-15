module
public import OpenTuring.SetTheory.Graphs.DirectedUnion
public import Foundation.FirstOrder.SetTheory.Recursion.Seq

/-! Increasing internally ordinal-indexed graph histories and their
actual directed union, including an initial seed graph. -/
@[expose] public section

namespace OpenTuring.SetTheory.Graphs

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def IncreasingHistory (seed history : V) : Prop := Seq history ∧
  (∀ i ∈ lh history, seed ⊆ znth history i) ∧
    ∀ i ∈ lh history, ∀ j ∈ lh history, i ∈ j → znth history i ⊆ znth history j

theorem increasingHistory_defined : ℒₛₑₜ-relation[V] (IncreasingHistory : V → V → Prop) := by
  unfold IncreasingHistory
  definability

noncomputable def historyFamily (seed history : V) : V := insert seed (range history)
noncomputable def historyUnion (seed history : V) : V := ⋃ˢ historyFamily seed history

theorem historyUnion_defined : ℒₛₑₜ-function₂[V] (historyUnion : V → V → V) := by
  unfold historyUnion historyFamily
  definability

theorem seed_mem_historyFamily (seed history : V) : seed ∈ historyFamily seed history := mem_insert.mpr (.inl rfl)

theorem value_mem_historyFamily {seed history i : V} (seq : Seq history) (member : i ∈ lh history) :
    znth history i ∈ historyFamily seed history :=
  mem_insert.mpr (.inr (mem_range_of_kpair_mem (seq.znth member)))

theorem seed_subset_historyUnion (seed history : V) : seed ⊆ historyUnion seed history :=
  member_subset_sUnion (seed_mem_historyFamily seed history)

theorem value_subset_historyUnion {seed history i : V} (seq : Seq history) (member : i ∈ lh history) :
    znth history i ⊆ historyUnion seed history := member_subset_sUnion (value_mem_historyFamily seq member)

theorem IncreasingHistory.comparable {seed history : V} (chain : IncreasingHistory seed history) :
    ∀ first ∈ historyFamily seed history, ∀ second ∈ historyFamily seed history, first ⊆ second ∨ second ⊆ first := by
  intro first firstIn second secondIn
  rcases mem_insert.mp firstIn with firstSeed | firstOld
  · subst first
    rcases mem_insert.mp secondIn with secondSeed | secondOld
    · subst second
      exact .inl (subset_refl _)
    · obtain ⟨j, entry⟩ := mem_range_iff.mp secondOld
      exact .inl (chain.1.znth_eq_of_mem entry ▸ chain.2.1 j (chain.1.lt_lh_of_mem entry))
  · rcases mem_insert.mp secondIn with secondSeed | secondOld
    · subst second
      obtain ⟨i, entry⟩ := mem_range_iff.mp firstOld
      exact .inr (chain.1.znth_eq_of_mem entry ▸ chain.2.1 i (chain.1.lt_lh_of_mem entry))
    · obtain ⟨i, firstEdge⟩ := mem_range_iff.mp firstOld
      obtain ⟨j, secondEdge⟩ := mem_range_iff.mp secondOld
      have iIn := chain.1.lt_lh_of_mem firstEdge
      have jIn := chain.1.lt_lh_of_mem secondEdge
      let _ := Seq.isOrdinal_of_mem_lh iIn
      let _ := Seq.isOrdinal_of_mem_lh jIn
      rw [← chain.1.znth_eq_of_mem firstEdge, ← chain.1.znth_eq_of_mem secondEdge]
      rcases IsOrdinal.mem_trichotomy i j with earlier | same | later
      · exact .inl (chain.2.2 i iIn j jIn earlier)
      · exact .inl (same ▸ subset_refl _)
      · exact .inr (chain.2.2 j jIn i iIn later)

theorem IncreasingHistory.directed {seed history : V} (chain : IncreasingHistory seed history) :
    DirectedGraphs (historyFamily seed history) := by
  intro first firstIn second secondIn
  rcases chain.comparable first firstIn second secondIn with forward | backward
  · exact ⟨second, secondIn, forward, subset_refl _⟩
  · exact ⟨first, firstIn, subset_refl _, backward⟩

end OpenTuring.SetTheory.Graphs
