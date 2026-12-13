module
import OpenTuring.SetTheory.Order.ModelHartogs

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory OpenTuring.SetTheory

example {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (X : V) :
    ∃ α : V, IsOrdinal α ∧ ¬α ≤# X :=
  exists_ordinal_not_cardLE X
