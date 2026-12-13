module
public import I0_387.Source.Sentences
public import OpenTuring.SetTheory.Rank.FoundationStageFamilies

@[expose] public section

namespace I0_387.Source

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Rank

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The cumulative hierarchy realizes the emitted stage clause in every
model of ZF, using a set of levels indexed by an internal ordinal. -/
theorem stage_cumulativeLevel (a : Ordinal V) :
    stage (fun x y : V => x ∈ y) (cumulativeLevel (a : V)) := by
  let L := repl (cumulativeLevel : V → V) cumulativeLevel_defined (a.succ : V)
  have member (z : V) : z ∈ L ↔ ∃ b ∈ (a.succ : V), z = cumulativeLevel b := repl_spec _
  refine ⟨L, (member _).mpr ⟨a, mem_succ_self _, rfl⟩, ?_⟩
  intro z hz x hx
  obtain ⟨b, inInitial, rfl⟩ := (member z).mp hz
  let β : Ordinal V := (IsOrdinal.of_mem inInitial).toOrdinal
  obtain ⟨γ, earlier, contains⟩ := (mem_cumulativeLevel β).mp hx
  have γIn : γ ∈ (a.succ : V) := a.succ.ordinal.transitive _ inInitial _ earlier
  refine ⟨cumulativeLevel γ, (member _).mpr ⟨γ, γIn, rfl⟩, fun y => ⟨contains y, ?_⟩⟩
  intro sub
  exact (mem_cumulativeLevel β).mpr ⟨γ, earlier, sub⟩

theorem stage_iff_cumulativeLevel (d : V) :
    stage (fun x y : V => x ∈ y) d ↔ IsLevel d := by
  constructor
  · rintro ⟨L, present, stages⟩
    apply stages_are_levels (L := L) _ d present
    intro a inside
    apply (stageClosure_iff_equation L a).mp
    intro x member
    obtain ⟨b, inL, witness⟩ := stages a inside x member
    exact ⟨b, inL, fun y hy => (witness y).1 hy, fun y hy => (witness y).2 hy⟩
  · rintro ⟨α, ordinal, rfl⟩
    exact stage_cumulativeLevel ordinal.toOrdinal

theorem stage_transitive {d : V} (st : stage (fun x y : V => x ∈ y) d) : IsTransitive d := by
  obtain ⟨α, ordinal, rfl⟩ := (stage_iff_cumulativeLevel d).mp st
  exact level_transitive ordinal.toOrdinal

end I0_387.Source
