module
public import OpenTuring.SetTheory.Order.FiniteSetBridge
public import OpenTuring.SetTheory.Graphs.InjectionRetraction

/-! Every internally finite set has an internally finite sequence
enumeration.  The graph is constructed by reversing an internal injection. -/
@[expose] public section

namespace OpenTuring.SetTheory.Order.InternallyFinite

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem enumeration {A : V} (finite : InternallyFinite A) :
    ∃ sequence, Seq sequence ∧ lh sequence ∈ (ω : V) ∧ SetTheory.range sequence = A := by
  rcases eq_empty_or_isNonempty A with empty | populated
  · refine ⟨∅, seq_empty, ?_, ?_⟩
    · simpa using (empty_mem_ω (V := V))
    · simpa using empty.symm
  · obtain ⟨n, natural, injection⟩ := finite
    obtain ⟨graph, function, onto⟩ := surjection_of_cardLE populated injection
    have sequence : Seq graph :=
      ⟨IsFunction.of_mem function, n, domain_eq_of_mem_function function, IsOrdinal.nat natural⟩
    exact ⟨graph, sequence, (sequence.lh_eq_of (domain_eq_of_mem_function function)).symm ▸ natural, onto⟩

end OpenTuring.SetTheory.Order.InternallyFinite
