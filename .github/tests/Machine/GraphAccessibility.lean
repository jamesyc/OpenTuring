module

import OpenTuring.Machine.Binary.Terminal.Accessibility

open OpenTuring.Machine.Binary.Terminal

-- A nonzero initial state; leaving it requires reading a one.
private def testMachine (exit : Bool) : TM 2 where
  trans q b := if q == 0 then .halt else .go false .left (if b && exit then 0 else 1)

example : ∀ q, (testMachine true).GraphAccessible 1 q :=
  (testMachine true).all_accessible_of_mask 1 (by decide +kernel)

-- Removing the only exit leaves exactly the initial state marked.
example : (testMachine false).graphMask 1 = 2 := by decide +kernel
