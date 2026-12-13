module
import OpenTuring.SetTheory.Recursion.DefinableSelection

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory FFL.FirstOrder.SetTheory.Replacement
open OpenTuring.SetTheory.Recursion

example {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (allowed : V → V → Prop) (select : V → V) (defined : ℒₛₑₜ-function₁ select)
    (valid : ∀ prior, allowed prior (select prior)) :
    ∃ F : V → V, ∃ hF : ℒₛₑₜ-function₁ F, ∀ a : Ordinal V,
      allowed (repl (fun b => ⟨b, F b⟩ₖ) (by definability) (a : V)) (F a) :=
  recursion_of_definable_selector allowed select defined valid
