module
import OpenTuring.RegisterMachine.Tape.NativeHandoff

set_option warningAsError true
assert_not_imported OpenTuring.RegisterMachine.Tape.UnaryLocalArithmetic
  OpenTuring.RegisterMachine.Tape.UnaryDecoder

namespace NativeHandoffConsumer

open OpenTuring.Machine.Binary.Terminal
open OpenTuring.RegisterMachine.UnaryDecoder
open OpenTuring.RegisterMachine.UnaryDecoder.NativeHandoff
open OpenTuring.RegisterMachine.UnaryFrame

-- Two addressable blocks. Both return states halt on their next step, so
-- neither implements a scanning controller. The core proof must stop first.
private def hw : LeftShiftArithHW 15 2 where
  root := 11
  copy0 := 0
  copy1 := 1
  delBegin := 2
  delTest := 3
  retS := 4
  retZ := 5
  gateArith := 6
  readSuccess := 7
  readZero := 8
  chainI j := match j with | 0 => 0 | 1 => 9 | 2 => 10 | _ => 11
  chainD j := match j with | 0 => 2 | 1 => 12 | 2 => 13 | _ => 14
  winWidth := 0
  homeGuard := []

private def toy : TM 15 where
  trans q bit := match q.val with
    | 0 => .go true .left (if bit then 0 else 1)
    | 1 => if bit then .go false .left 0 else .go true .right 3
    | 2 => if bit then .go true .left 3 else .go false .right 8
    | 3 => .go false .right (if bit then 4 else 5)
    | 4 => if bit then .go true .left 4 else .go false .right 6
    | 5 => .go bit .right (if bit then 5 else 2)
    | 6 => if bit then .go true .left 1 else .go true .right 7
    | 7 | 8 => .halt bit .left
    | 9 => .go bit .left (if bit then q else 0)
    | 12 => .go bit .left (if bit then q else 2)
    | _ => .go bit .left (if bit then q else q - 1)

private theorem core : hw.CoreChecked toy.trans Transition.go :=
  hw.coreChecked_of_checkArithmeticCore _ _ (by decide)

example : hw.checkCore toy.trans Transition.go = false := by decide

-- Start at a literal state on the cap; run through a nonempty prefix,
-- increment the next block, and stop at the success endpoint.
example (x value padding : Nat) (post : List Nat) (right : List Bool) (cap : Int) :
    toy.Reaches (capFrame 11 cap padding (x :: value :: post) right).toConfig
      (successFrame 7 (cap - padding) (x :: (value + 1) :: post)
        true (List.replicate padding true ++ right)).toConfig := by
  have chains := hw.chainsChecked_of_checkChains toy.trans Transition.go (by decide)
  obtain ⟨_, _, selected⟩ := select toy hw.chainI 3
    (fun j lo hi => (chains.chainRows j lo hi).1)
    (fun j lo hi => (chains.chainRows j lo hi).2.1)
    [x] post value padding right cap (by simp)
  have changed := increment toy hw core [x] post value true (List.replicate padding true ++ right)
    (cap - (padding + 1 : Nat) - 2 - (registerBits [x] []).length)
  rw [show cap - (padding + 1 : Nat) - 2 - (registerBits [x] []).length +
      (registerBits [x] []).length + 3 = cap - padding by omega] at changed
  exact (TM.reaches_of_zsteps selected).trans changed

-- A selected block needs no cap or padding hypothesis: even the first
-- symbol beyond the gate is arbitrary, and the entire tail is preserved.
example (pre post : List Nat) (v : Nat) (b : Bool) (tail : List Bool) (head : Int) :
    toy.Reaches (selectedFrame 2 head pre (v + 1) post b tail).toConfig
      (successFrame 7 (head + (registerBits pre []).length + 3)
        (pre ++ v :: post) b tail).toConfig :=
  decrement_positive toy hw core pre post v b tail head

example (pre post : List Nat) (b : Bool) (tail : List Bool) (head : Int) :
    toy.Reaches (selectedFrame 2 head pre 0 post b tail).toConfig
      (zeroFrame 8 (head + (registerBits pre []).length + 3)
        (pre ++ 0 :: post) b tail).toConfig :=
  decrement_zero toy hw core pre post b tail head

end NativeHandoffConsumer
