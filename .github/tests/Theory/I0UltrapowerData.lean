module
import OpenTuring.Theory.I0.UltrapowerSemantics
import OpenTuring.Theory.I0.Iteration.Ultrapower.UltrapowerRepresentatives

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory OpenTuring.Theory.I0
open OpenTuring.SetTheory.Classes (ConstructiblePoint)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] {X : V}

example (r : Representative X) : Iteration.Representative X := r
example (r : Iteration.Representative X) : Admissible X r.graph.val := r.admissible
noncomputable example (r : Representative X) (x : ConstructiblePoint X) : ConstructiblePoint X :=
  Iteration.Representative.value r x
