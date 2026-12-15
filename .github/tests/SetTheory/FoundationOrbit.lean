module
import OpenTuring.SetTheory.Recursion.FoundationOrbit

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Recursion

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

-- The ordinary successor example ranges over the internal omega, not Lean's Nat.
example : ∃ s ∈ (ω : V) ^ (ω : V), znth s 0 = 0 ∧
    ∀ n ∈ (ω : V), znth s (SetTheory.succ n) = SetTheory.succ (znth s n) := by
  have preserve (a b : V) (ha : a ∈ (ω : V)) (hb : b ∈ (ω : V)) (ab : a ∈ b) :
      SetTheory.succ a ∈ SetTheory.succ b := by
    let : IsOrdinal a := IsOrdinal.nat ha
    let : IsOrdinal b := IsOrdinal.nat hb
    have included : SetTheory.succ a ⊆ b := by
      intro y h
      rcases mem_succ_iff.mp h with equal | ay
      · exact equal.symm ▸ ab
      · exact IsTransitive.transitive a ab y ay
    exact mem_succ_iff.mpr (IsOrdinal.subset_iff.mp included)
  obtain ⟨s, fn, zero, step⟩ :=
    boundedIncreasingOrbit (V := V) SetTheory.succ (by definability)
      zero_mem_ω (fun _ => ω_succ_closed) preserve (mem_succ_self _)
  exact ⟨s, fn, zero, fun n hn => (step n hn).2.1⟩
