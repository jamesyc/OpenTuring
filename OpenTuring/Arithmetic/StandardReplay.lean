module
public import OpenTuring.Arithmetic.StandardRun

open OpenTuring.Arithmetic.Machine (clock_nat)
@[expose] public section

namespace OpenTuring.Arithmetic.Machine

open OpenTuring.Machine.Packed

variable {format : OpenTuring.Machine.Packed.RowFormat}

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem clock_cast (m : Machine format) (n c : Nat) :
    clock m (n : M) (c : M) =
      ((clock (M := Nat) m n c : Nat) : M) :=
  binary_value_cast (clockBlueprint m).resultDef
    (clock m) (clock m)
    (fun _ _ => (clock_eval _ _ _ _).mpr rfl)
    (clock_eval _) n c

theorem replay_of_run (m : Machine format) {n : Nat} {start stop : Configuration}
    (runTo : OpenTuring.PartialRun.advance (step m) start n = some stop) :
    clock m (n : M) (encodeLiteral start : M) = (encodeLiteral stop : M) := by
  rw [clock_cast,clock_nat,totalRun_of_run _ runTo]

end OpenTuring.Arithmetic.Machine
