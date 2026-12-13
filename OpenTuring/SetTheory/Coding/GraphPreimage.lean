module
public import OpenTuring.SetTheory.Graphs.BoundedPreimage
public import OpenTuring.SetTheory.Coding.SetAssignments

/-! Calibrate bounded preimages against the assignment-code lookup relation. -/
@[expose] public section

namespace OpenTuring.SetTheory

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.AssignmentCode (At)
open OpenTuring.SetTheory.Coding.SetAssignments (at_iff_mem_kpair)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "E" => (fun (x y : V) => x ∈ y)

theorem mem_boundedPreimage_at {W graph A t : V} :
    t ∈ boundedPreimage W graph A ↔ t ∈ W ∧ ∃ u ∈ A, At E graph t u := by
  simp [mem_boundedPreimage, at_iff_mem_kpair]

end OpenTuring.SetTheory
