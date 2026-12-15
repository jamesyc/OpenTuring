module
public import OpenTuring.SetTheory.Recursion.FoundationIteration
import OpenTuring.SetTheory.Recursion.FoundationSequences

/-! An internally indexed orbit of a definable map that preserves membership. -/
@[expose] public section

namespace OpenTuring.SetTheory.Recursion

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A definable self-map of a set with a rising first step and preservation
of membership has a rising orbit indexed by the model's own `ω`. Neither
external well-foundedness nor an ordinal condition on the carrier is needed. -/
theorem boundedIncreasingOrbit {seed bound : V} (f : V → V)
    (defined : ℒₛₑₜ-function₁[V] f) (inside : seed ∈ bound)
    (closed : ∀ a ∈ bound, f a ∈ bound)
    (preserves : ∀ a b, a ∈ bound → b ∈ bound → a ∈ b → f a ∈ f b)
    (first : seed ∈ f seed) :
    ∃ s ∈ bound ^ (ω : V), znth s 0 = seed ∧
      ∀ n ∈ (ω : V), znth s n ∈ bound ∧
        znth s (SetTheory.succ n) = f (znth s n) ∧ znth s n ∈ znth s (SetTheory.succ n) := by
  obtain ⟨r, rDef, start, step⟩ := definable_iteration seed f defined
  have invariant : ∀ n ∈ (ω : V), r n ∈ bound ∧ r n ∈ r (SetTheory.succ n) := by
    apply naturalNumber_induction (P := fun n => r n ∈ bound ∧ r n ∈ r (SetTheory.succ n))
      (by definability)
    · rw [step 0 zero_mem_ω, start]
      exact ⟨inside, first⟩
    · intro n hn ih
      have nextIn : r (SetTheory.succ n) ∈ bound := (step n hn).symm ▸ closed _ ih.1
      refine ⟨nextIn, ?_⟩
      rw [step _ (ω_succ_closed hn)]
      have rise := preserves (r n) (r (SetTheory.succ n)) ih.1 nextIn ih.2
      rwa [← step n hn] at rise
  have graph : ℒₛₑₜ-relation[V] (fun n z => z = r n) := by definability
  obtain ⟨s, fn, entry⟩ := functionFromRelation graph
    (fun n hn => ⟨r n, ⟨(invariant n hn).1, rfl⟩, fun _ h => h.2⟩)
  have seq : Seq s := ⟨IsFunction.of_mem fn, ω, domain_eq_of_mem_function fn, inferInstance⟩
  have read (n : V) (hn : n ∈ (ω : V)) : znth s n = r n :=
    seq.znth_eq_of_mem ((entry n (r n)).mpr ⟨hn, (invariant n hn).1, rfl⟩)
  refine ⟨s, fn, (read _ zero_mem_ω).trans start, fun n hn => ?_⟩
  rw [read n hn, read _ (ω_succ_closed hn)]
  exact ⟨(invariant n hn).1, step n hn, (invariant n hn).2⟩

end OpenTuring.SetTheory.Recursion
