module
import OpenTuring.Arithmetic.Model.PA.Packing

open _root_.FirstOrder _root_.FirstOrder.Language OpenTuring.Arithmetic.Model
open OpenTuring.FirstOrder

universe u v
variable {A : Type u} [L_arith.Structure A]

-- The first field is outermost, and the exterior is not a fixed terminator.
example (x y tail : A) : packListC [x, y] tail = pairC A x (pairC A y tail) := rfl

-- A finite script may select nonconstant entries in an independent universe,
-- in any order, with repetitions, and use another projection as its exterior.
example (hPA : A ⊨ PA) {ι : Type v} {n : Nat} (script : List ι)
    (read : ι → Fin n) (tail : Fin n) :
    FiniteDefinableFunction L_arith A (fun args =>
      (script.map (fun i => args (read i))).foldr (pairC A) (args tail)) :=
  pa_packListC_map_defined hPA script (fun i args => args (read i))
    (fun i => .proj (read i)) (.proj tail)
