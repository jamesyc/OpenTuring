module
public import OpenTuring.SetTheory.Order.SuccessorCardinal

/-! One fixed membership formula for the Hartogs successor operation.
The formula is independent of the model and does not select a new
definition separately in each structure. -/
@[expose] public section

namespace OpenTuring.SetTheory.Order
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

def successorCardinalDef : SetTheorySemisentence 2 :=
  “a k. !IsOrdinal.dfn a ∧ ¬!CardLE.dfn a k ∧
    ∀ b, !IsOrdinal.dfn b → ¬!CardLE.dfn b k → a ⊆ b”

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem successorCardinal_defines :
    DefinedFunction (fun v : Fin 1 → V => successorCardinal (v 0)) successorCardinalDef :=
  .mk fun v => by
    simp [successorCardinalDef, IsOrdinal.defined.iff, CardLE.defined.iff]
    change FirstOrdinal (fun k a : V => ¬a ≤# k) (v 1) (v 0) ↔
      v 0 = successorCardinal (v 1)
    constructor
    · intro chosen
      exact subset_antisymm
        (chosen.2.2 _ (successorCardinal_spec (v 1)).1 (successorCardinal_spec (v 1)).2.1)
        ((successorCardinal_spec (v 1)).2.2 _ chosen.1 chosen.2.1)
    · intro same
      exact same ▸ successorCardinal_spec (v 1)

end OpenTuring.SetTheory.Order
