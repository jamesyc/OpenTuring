module
public import OpenTuring.SetTheory.Order.FiniteGraphs

/-! Domains and ranges of internally finite function graphs are finite,
using their actual pair-projection images. -/
@[expose] public section

namespace OpenTuring.SetTheory.Order.InternallyFinite

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem graph_domain {graph : V} (finite : InternallyFinite graph) (function : IsFunction graph) :
    InternallyFinite (domain graph) := by
  let _ := function
  have same : domain graph = repl kpair.π₁ (by definability) graph := by
    apply mem_ext_iff.mpr
    intro point
    rw [mem_domain_iff, repl_spec]
    constructor
    · rintro ⟨target, entry⟩
      exact ⟨⟨point, target⟩ₖ, entry, by simp⟩
    · rintro ⟨pair, entry, reads⟩
      obtain ⟨x, y, rfl⟩ := IsFunction.mem_eq_kpair entry
      have same : point = x := by simpa only [kpair.π₁_kpair] using reads
      exact ⟨y, same.symm ▸ entry⟩
  rw [same]
  exact finite.image kpair.π₁ (by definability)

theorem graph_range {graph : V} (finite : InternallyFinite graph) (function : IsFunction graph) :
    InternallyFinite (SetTheory.range graph) :=
  (finite.graph_domain function).function_range function.mem_function

end OpenTuring.SetTheory.Order.InternallyFinite
