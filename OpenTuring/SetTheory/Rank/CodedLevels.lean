module
public import OpenTuring.SetTheory.Rank.FoundationSemantics
public import OpenTuring.SetTheory.Rank.FoundationCollection
public import OpenTuring.SetTheory.Coding.FoundationOperations
public import Foundation.FirstOrder.SetTheory.ZF.ZF
public import OpenTuring.SetTheory.Rank.CodedStage
public import OpenTuring.SetTheory.Rank.CodedWitness

@[expose] public section

open OpenTuring.SetTheory
namespace OpenTuring.SetTheory.RankStage
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevel_defined mem_cumulativeLevel cumulativeLevel_mono)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Conversely, the image of the ordinals through a fixed level supplies
a stage family for that level. -/
theorem level_has_stages (α : Ordinal V) :
    ∃ L : V, (∀ a ∈ L, Equation L a) ∧ cumulativeLevel (α : V) ∈ L := by
  letI : IsOrdinal (α : V) := α.ordinal
  have bound : IsOrdinal (SetTheory.succ (α : V)) := IsOrdinal.succ
  let L := repl cumulativeLevel cumulativeLevel_defined (SetTheory.succ (α : V))
  have spec (b : V) : b ∈ L ↔ ∃ β ∈ SetTheory.succ (α : V), b = cumulativeLevel β := repl_spec _
  refine ⟨L, ?_, (spec _).mpr ⟨α, mem_succ_self _, rfl⟩⟩
  intro a ha x
  obtain ⟨β, atβ, rfl⟩ := (spec a).mp ha
  have βOrd := IsOrdinal.of_mem atβ
  have levels : x ∈ cumulativeLevel β ↔ ∃ b ∈ β, x ⊆ cumulativeLevel b :=
    mem_cumulativeLevel βOrd.toOrdinal
  rw [levels]
  constructor
  · rintro ⟨γ, below, bounded⟩
    have γIn : γ ∈ SetTheory.succ (α : V) :=
      bound.toIsTransitive.transitive β atβ γ below
    exact ⟨cumulativeLevel γ, (spec _).mpr ⟨γ, γIn, rfl⟩,
      (mem_cumulativeLevel βOrd.toOrdinal).mpr ⟨γ, below, fun _ h => h⟩, bounded⟩
  · rintro ⟨b, bL, bIn, bounded⟩
    obtain ⟨γ, gIn, rfl⟩ := (spec b).mp bL
    have γOrd := IsOrdinal.of_mem gIn
    have below : γ ∈ β := by
      by_contra notBelow
      have le : βOrd.toOrdinal ≤ γOrd.toOrdinal := le_of_not_gt notBelow
      exact mem_irrefl _ (cumulativeLevel_mono le _ bIn)
    exact ⟨γ, below, bounded⟩


end OpenTuring.SetTheory.RankStage
