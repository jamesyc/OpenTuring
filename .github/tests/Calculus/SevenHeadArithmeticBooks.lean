module
import OpenTuring.Calculus.SevenHead.Books.Arithmetic

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open OpenTuring.Calculus.SevenHead.Books

example {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    {K : Operators M} {T : Presentation M} {f : M}
    (proof : Proves Arithmetic.sequences K T f) : ∃ book : M, Seq book :=
  let ⟨book, h, _, _⟩ := Arithmetic.proves_iff.mp proof
  ⟨book, h⟩
