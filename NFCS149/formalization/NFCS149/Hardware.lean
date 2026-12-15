module

public import NFCS149.Table
public import OpenTuring.RegisterMachine.Tape.UnaryDecoderProtocol

/-! Unbounded arithmetic gadgets of the exact transition table.

The shared selector, copy, and return lemmas apply to arbitrary register values
and arbitrary surrounding tape tails. Successful returns stop at state 31;
zero returns stop at state 26. State 31 immediately enters the optimized
controller on a `true` symbol, so it is not the rightward self-scanning return
state required by the complete `Hardware.Checked` interface. These local laws
do not assert controller correctness or initialization of all eight registers.
-/

@[expose] public section
namespace NFCS149
open OpenTuring.Machine.Binary.Terminal
open OpenTuring.RegisterMachine.UnaryDecoder
open OpenTuring.RegisterMachine.UnaryFrame

def hardware : LeftShiftArithHW 149 8 where
  root := 127
  copy0 := 47
  copy1 := 2
  delBegin := 3
  delTest := 4
  retS := 5
  retZ := 6
  gateArith := 32
  readSuccess := 31
  readZero := 26
  chainI j := if h : 1 ≤ j ∧ j ≤ 9 then ⟨j + 6, by omega⟩ else 47
  chainD j := if h : 1 ≤ j ∧ j ≤ 9 then ⟨j + 15, by omega⟩ else 3
  winWidth := 39
  homeGuard := [true, false, false, false, true, false, true, false, true, true]

set_option maxRecDepth 10000 in
/-- Both nine-state selector chains satisfy their complete row contract. -/
theorem hardware_chains_check :
    hardware.checkChains machine.trans Transition.go = true := by
  decide +kernel

theorem hardware_chains_checked : hardware.ChainsChecked machine.trans Transition.go :=
  hardware.chainsChecked_of_checkChains machine.trans Transition.go hardware_chains_check

/-- Every selector row used by the unbounded scans. -/
theorem selector_rows (j : Nat) (positive : 1 ≤ j) (bounded : j ≤ 9) :
    machine.trans (hardware.chainI j) false = .go false .left (hardware.chainI (j - 1)) ∧
    machine.trans (hardware.chainI j) true = .go true .left (hardware.chainI j) ∧
    machine.trans (hardware.chainD j) false = .go false .left (hardware.chainD (j - 1)) ∧
    machine.trans (hardware.chainD j) true = .go true .left (hardware.chainD j) :=
  hardware_chains_checked.chainRows j positive bounded

set_option maxRecDepth 10000 in
theorem hardware_core_check :
    hardware.checkArithmeticCore machine.trans Transition.go = true := by
  decide +kernel

theorem hardware_core_checked : hardware.CoreChecked machine.trans Transition.go :=
  hardware.coreChecked_of_checkArithmeticCore machine.trans Transition.go hardware_core_check

/-- The fourteen arithmetic-core rows used before the return handoff. -/
theorem arithmetic_core_rows :
    machine.trans hardware.copy0 false = .go true .left hardware.copy1 ∧
    machine.trans hardware.copy0 true = .go true .left hardware.copy0 ∧
    machine.trans hardware.copy1 false = .go true .right hardware.delTest ∧
    machine.trans hardware.copy1 true = .go false .left hardware.copy0 ∧
    machine.trans hardware.delBegin false = .go false .right hardware.readZero ∧
    machine.trans hardware.delBegin true = .go true .left hardware.delTest ∧
    machine.trans hardware.delTest false = .go false .right hardware.retZ ∧
    machine.trans hardware.delTest true = .go false .right hardware.retS ∧
    machine.trans hardware.gateArith false = .go true .right hardware.readSuccess ∧
    machine.trans hardware.gateArith true = .go true .left hardware.copy1 ∧
    machine.trans hardware.retS false = .go false .right hardware.gateArith ∧
    machine.trans hardware.retS true = .go true .left hardware.retS ∧
    machine.trans hardware.retZ false = .go false .right hardware.delBegin ∧
    machine.trans hardware.retZ true = .go true .right hardware.retZ :=
  let h := hardware_core_checked
  ⟨h.copy0Off, h.copy0On, h.copy1Off, h.copy1On, h.delBeginOff, h.delBeginOn, h.delTestOff,
    h.delTestOn, h.gateOff, h.gateOn, h.returnSuccessOff, h.returnSuccessOn, h.returnZeroOff,
    h.returnZeroOn⟩

/-- State 31 hands a successful arithmetic return to the optimized controller. -/
theorem success_handoff_rows :
    machine.trans hardware.readSuccess false = .go false .left 45 ∧
    machine.trans hardware.readSuccess true = .go true .left 28 := ⟨rfl, rfl⟩

/-- The zero-return endpoint retains its rightward scan on a marked cell. -/
theorem zero_handoff_rows :
    machine.trans hardware.readZero false = .go true .right 27 ∧
    machine.trans hardware.readZero true = .go true .right hardware.readZero := ⟨rfl, rfl⟩

set_option maxRecDepth 10000 in
/-- The complete shared decoder contract is not satisfied by this controller:
its success endpoint has no rightward self-loop. -/
theorem hardware_full_check_rejected : hardware.checkArithHW machine = false := by
  decide +kernel

/-- Select an increment target across at most eight preceding registers.
The register values and both exterior tape tails are unrestricted. -/
theorem increment_selector (pre : List Nat) (bound : pre.length + 1 ≤ 9)
    (L R : List Bool) (nextCur : Bool) (head : Int) :
    ∃ k : Nat, 0 < k ∧
      machine.zsteps k ⟨some (hardware.chainI (pre.length + 1)), head,
        ⟨registerBits pre (nextCur :: L), false, R⟩⟩ =
      ⟨some hardware.copy0, head - 1 - (registerBits pre []).length,
        ⟨L, nextCur, (registerBits pre []).reverse ++ false :: R⟩⟩ :=
  zsteps_chainScan machine hardware.chainI 9
    (fun j lower upper => (selector_rows j lower upper).1)
    (fun j lower upper => (selector_rows j lower upper).2.1)
    pre bound L R nextCur head

/-- Select a decrement target across at most eight preceding registers. -/
theorem decrement_selector (pre : List Nat) (bound : pre.length + 1 ≤ 9)
    (L R : List Bool) (nextCur : Bool) (head : Int) :
    ∃ k : Nat, 0 < k ∧
      machine.zsteps k ⟨some (hardware.chainD (pre.length + 1)), head,
        ⟨registerBits pre (nextCur :: L), false, R⟩⟩ =
      ⟨some hardware.delBegin, head - 1 - (registerBits pre []).length,
        ⟨L, nextCur, (registerBits pre []).reverse ++ false :: R⟩⟩ :=
  zsteps_chainScan machine hardware.chainD 9
    (fun j lower upper => (selector_rows j lower upper).2.2.1)
    (fun j lower upper => (selector_rows j lower upper).2.2.2)
    pre bound L R nextCur head

/-- Move the blank hole across any safe segment and stop at state 31.
No transition from state 31 is used by this theorem. -/
theorem bubble_return {xs : List Bool} (safe : SafeRight xs)
    (L R : List Bool) (nextCur : Bool) (head : Int) :
    ∃ k : Nat, 0 < k ∧
      machine.zsteps k ⟨some hardware.retS, head,
        Zipper.withRightPrefix (false :: L) xs false (false :: nextCur :: R)⟩ =
      ⟨some hardware.readSuccess, head + xs.length + 2,
        ⟨true :: false :: false :: (xs.reverse ++ L), nextCur, R⟩⟩ :=
  zsteps_bubbleZeroRight machine 5 32 2 4 31 rfl rfl rfl rfl rfl rfl
    safe L R nextCur head

/-- Copy the entire supplied register suffix and return to state 31.
The equality is on full tape configurations, allowing redundant exterior
blank cells in the zipper representation. Register values are unbounded. -/
theorem copy_shift_return (post : List Nat) {xs : List Bool} (safe : SafeRight xs)
    (R : List Bool) (nextCur : Bool) (head : Int) :
    ∃ k : Nat, 0 < k ∧
      (machine.zsteps k ⟨some hardware.copy1, head,
        ⟨(registerBits post []).tail, (registerBits post []).headD false,
          true :: (xs ++ false :: false :: nextCur :: R)⟩⟩).toConfig =
      (⟨some hardware.readSuccess, head + xs.length + 4,
        ⟨true :: false :: false :: (xs.reverse ++ [true, false] ++ registerBits post []),
          nextCur, R⟩⟩ : ZConfig 149).toConfig :=
  zsteps_copyShiftAndReturn machine 47 2 4 5 32 31 rfl rfl rfl rfl rfl rfl rfl rfl rfl
    post safe R nextCur head

/-- Return from a zero decrement across any safe segment, preserving that
segment and stopping at state 26. -/
theorem zero_return {xs : List Bool} (safe : SafeRight xs)
    (L R : List Bool) (nextCur : Bool) (head : Int) :
    ∃ k : Nat, 0 < k ∧
      machine.zsteps k ⟨some hardware.retZ, head,
        Zipper.withRightPrefix L xs false (false :: nextCur :: R)⟩ =
      ⟨some hardware.readZero, head + xs.length + 2,
        ⟨false :: false :: (xs.reverse ++ L), nextCur, R⟩⟩ :=
  zsteps_decZeroReturn machine 6 3 4 26 rfl rfl rfl rfl rfl
    safe L R nextCur head

end NFCS149
