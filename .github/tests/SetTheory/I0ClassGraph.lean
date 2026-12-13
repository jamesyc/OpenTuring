module
import OpenTuring.Theory.I0.ClassGraph

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Classes OpenTuring.Theory.I0

example {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    {height κ lower X U graph : V} (w : Witness height κ lower X U graph) :
    Function.Injective w.classGraphEmbedding.map :=
  w.classGraphEmbedding.injective
