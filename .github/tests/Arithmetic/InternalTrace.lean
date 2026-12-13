module
import OpenTuring.Arithmetic.InternalTrace

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open OpenTuring.Arithmetic.InternalTrace
open scoped FFL.FirstOrder.Arithmetic

example {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    {edge : M → M → Prop} {length start middle finish : M}
    (earlier : Chain edge length start middle) (last : edge middle finish) :
    Chain edge (length + 1) start finish :=
  Chain.trans earlier (Chain.single last)
