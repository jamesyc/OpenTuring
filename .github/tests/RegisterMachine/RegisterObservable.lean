module
import OpenTuring.RegisterMachine.Observable

open OpenTuring.RegisterMachine.Observable

private def dec : Program Nat Nat
  | 0 => some (.dec 3 2 1)
  | _ => some .halt

example : successors dec dec (0, 0) = some [(2, 2), (1, 1)] := by decide

example (store : (Store Nat)) : Halts dec 0 store := by
  by_cases zero : store 3 = 0
  · exact .zero rfl zero (.stop rfl)
  · exact .pos rfl zero (.stop rfl)

-- Symbolic register domains are independent of control-label types.
private def symbolic : Program Bool Unit := fun _ => some (.dec true () ())
example (s : Store Bool) : nextState (.dec true (zeroTarget := 2) (positiveTarget := 3)) s =
    if s true = 0 then some (2, s) else some (3, OpenTuring.Store.set s true (s true - 1)) := rfl
