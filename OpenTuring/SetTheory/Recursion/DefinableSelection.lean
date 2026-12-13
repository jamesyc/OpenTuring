module
public import OpenTuring.SetTheory.Recursion.FoundationSemantics

/-! A definable selector for the next value suffices for recursion in ZF,
even if the allowed update relation has many possible values. -/
@[expose] public section

namespace OpenTuring.SetTheory.Recursion

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory FFL.FirstOrder.SetTheory.Replacement
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem recursion_of_definable_selector (allowed : V → V → Prop) (select : V → V)
    (defined : ℒₛₑₜ-function₁ select) (valid : ∀ prior, allowed prior (select prior)) :
    ∃ F : V → V, ∃ hF : ℒₛₑₜ-function₁ F, ∀ a : Ordinal V,
      allowed (repl (fun b => ⟨b, F b⟩ₖ) (by definability) (a : V)) (F a) := by
  refine ⟨transfiniteRec select defined, transfiniteRec_definable defined, fun a => ?_⟩
  conv_rhs => rw [transfiniteRec_spec select defined a]
  exact valid _

end OpenTuring.SetTheory.Recursion
