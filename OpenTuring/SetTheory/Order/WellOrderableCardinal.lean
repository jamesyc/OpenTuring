module
public import OpenTuring.SetTheory.Collapse.OrdinalOrder

/-! The initial ordinal of an internally well-orderable set in ZF. -/
@[expose] public section

namespace OpenTuring.SetTheory.Order

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory OpenTuring.SetTheory.Collapse

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Collapse the supplied order to obtain an ordinal representative, then
minimize among the ordinals admitting internal injections in both directions. -/
theorem initialOrdinal_of_wellOrder (W : V) (R : V → V → Prop) (defined : ℒₛₑₜ-relation[V] R)
    (wf : InternallyWellFounded W R) (linear : ∀ a ∈ W, ∀ b ∈ W, R a b ∨ a = b ∨ R b a) :
    ∃ k : Ordinal V, W ≋ (k : V) ∧ ∀ o : Ordinal V, W ≋ (o : V) → k ≤ o := by
  obtain ⟨o, g, collapse⟩ := ordinal_collapse_of_well_order W R defined wf linear
  apply exists_minimal (fun x : V => W ≋ x) (by definability)
  refine ⟨o, ⟨g, collapse.function, fun x y z hx hy => (collapse.reflects x y z z hx hy).1.mpr rfl⟩,
    reverseChart W (o : V) g, collapse.reverseChart.1, ?_⟩
  intro x y z hx hy
  have first := (collapse.reverseChart_mem_iff x z).mp hx
  have second := (collapse.reverseChart_mem_iff y z).mp hy
  exact (collapse.reflects z z x y first second).1.mp rfl

end OpenTuring.SetTheory.Order
