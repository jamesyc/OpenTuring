module
import OpenTuring.Arithmetic.CodedVector

set_option warningAsError true in
assert_not_imported OpenTuring.Search.Arithmetic.WordEmission

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Arithmetic.CodedVector

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private def successorGraph : 𝚺ᴬ₁.Semisentence 2 := .mkSigma “out x. out = x + 1”

private theorem successor_defined : 𝚺ᴬ₁.DefinedFunction₁ (fun x : M => x + 1) successorGraph :=
  .mk fun v => by simp [successorGraph]

example (head front tail : M) :
    map successor_defined (head ∷ appendVector front tail) =
      (head + 1) ∷ appendVector (map successor_defined front) (map successor_defined tail) := by
  rw [map_cons, map_append]
