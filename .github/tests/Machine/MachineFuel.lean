module
import OpenTuring.Machine.Fuel

open OpenTuring.PartialRun

private def next (n : Nat) := some (n + 1)
private def stop (n : Nat) : Bool := decide (n < 2)

example : advance next 0 0 = some 0 := rfl
example : searchWithin next stop 0 0 = some 0 := rfl
example : searchAfterFirst next stop 0 0 = none := rfl
example : searchAfterFirst next stop 1 0 = some 1 := rfl

/-- Immediate failure must not traverse the remaining fuel, even in kernel reduction. -/
example (start : Nat) : advance (fun _ => none) start (10 ^ 100) = none := rfl

/-- The same early stop applies after a successful prefix. -/
example : advance (fun n : Nat => if n = 0 then some 1 else none) 0 (10 ^ 100) = none := rfl
