module
import OpenTuring.Theory.I0.ClassMap
import OpenTuring.Theory.I0.Iteration.Ultrapower.ClassElementarity

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.Theory.I0 OpenTuring.SetTheory.Classes
open OpenTuring.FirstOrder.MembershipFragment (Elementary)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
  {h κ W X U g : V} (w : Iteration.Witness h κ W X U g)

-- Same function, no comparison theorem or second choice of images.
example : Iteration.Witness.classMap w = Witness.classMap w := rfl

-- Keep both calling conventions for the unique value.
example (x : ConstructiblePoint X) (y : V) (hy : MapAt X U x.val y) :
    (Witness.classMap w x).val = y ∧ (Iteration.Witness.classMap w x).val = y :=
  ⟨Witness.classMap_value w x hy, Iteration.Witness.classMap_value w x y hy⟩

-- Either formula language applies directly to the other consumer's map.
example {n : Nat} (φ : SetTheorySemisentence n) (v : Fin n → ConstructiblePoint X) :
    φ.Evalb v ↔ φ.Evalb (Iteration.Witness.classMap w ∘ v) :=
  Witness.classMap_elementary w φ v

example : Elementary (fun x y : ConstructiblePoint X => x ∈ y) (Witness.classMap w) :=
  Iteration.Witness.classMap_elementary w
