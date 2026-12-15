module
import OpenTuring.RegisterMachine.Tape.UnaryHardware
import OpenTuring.RegisterMachine.Decoder.Forward
import OpenTuring.RegisterMachine.Decoder.Supported
import OpenTuring.RegisterMachine.RegisterGuard

set_option warningAsError true
assert_not_imported Mathlib.Computability.TuringMachine.Tape
  OpenTuring.Machine.Binary.Zipper OpenTuring.RegisterMachine.Tape.UnaryProtocol

namespace PartialDecoderConsumer

open OpenTuring.RegisterMachine OpenTuring.Machine.Binary

-- A one-register layout with a handoff instead of either read loop.
private def hw : UnaryProtocol.Hardware 13 1 where
  root := 8
  copy0 := 0
  copy1 := 1
  delBegin := 2
  delTest := 3
  retS := 4
  retZ := 5
  gateArith := 6
  readSuccess := 7
  readZero := 8
  chainI j := if j = 0 then 0 else if j = 1 then 9 else 10
  chainD j := if j = 0 then 2 else if j = 1 then 11 else 12
  winWidth := 2
  homeGuard := []

private def rows (q : Fin 13) (bit : Bool) : Action (Fin 13) :=
  match q.val with
  | 0 => if bit then ⟨true, .left, 0⟩ else ⟨true, .left, 1⟩
  | 1 => if bit then ⟨false, .left, 0⟩ else ⟨true, .right, 3⟩
  | 2 => if bit then ⟨true, .left, 3⟩ else ⟨false, .right, 8⟩
  | 3 => ⟨false, .right, if bit then 4 else 5⟩
  | 4 => if bit then ⟨true, .left, 4⟩ else ⟨false, .right, 6⟩
  | 5 => ⟨bit, .right, if bit then 5 else 2⟩
  | 6 => if bit then ⟨true, .left, 1⟩ else ⟨true, .right, 7⟩
  | 9 => ⟨bit, .left, if bit then q else 0⟩
  | 10 => ⟨bit, .left, if bit then q else 9⟩
  | 11 => ⟨bit, .left, if bit then q else 2⟩
  | 12 => ⟨bit, .left, if bit then q else 11⟩
  | _ => ⟨bit, .left, 0⟩

example : hw.ChainsChecked rows Action.mk :=
  hw.chainsChecked_of_checkChains _ _ (by decide)

example : hw.CoreChecked rows Action.mk :=
  hw.coreChecked_of_checkArithmeticCore _ _ (by decide)

example : hw.checkCore rows Action.mk = false := by decide
example : hw.check rows Action.mk = false := by decide

-- A second decoder adds a third selector stage for a second register.
-- Its native rows also implement both scans, unlike the first handoff.
private def scanning : UnaryProtocol.Hardware 15 2 where
  root := 0
  copy0 := 0
  copy1 := 1
  delBegin := 2
  delTest := 3
  retS := 4
  retZ := 5
  gateArith := 6
  readSuccess := 7
  readZero := 8
  chainI j := if j = 0 then 0 else if j = 1 then 9 else if j = 2 then 10 else 13
  chainD j := if j = 0 then 2 else if j = 1 then 11 else if j = 2 then 12 else 14
  winWidth := 4
  homeGuard := [true]

private def scans (q : Fin 15) (bit : Bool) : Action (Fin 15) :=
  if q = 7 ∨ q = 8 then ⟨bit, .right, q⟩
  else if h : q.val < 13 then
    let a := rows ⟨q.val, h⟩ bit
    ⟨a.write, a.direction, ⟨a.next.val, Nat.lt_trans a.next.isLt (by decide)⟩⟩
  else ⟨bit, .left, if bit then q else if q = 13 then 10 else 12⟩

example : scanning.ChainsChecked scans Action.mk :=
  scanning.chainsChecked_of_checkChains _ _ (by decide)

example : scanning.CoreChecked scans Action.mk :=
  scanning.coreChecked_of_checkArithmeticCore _ _ (by decide)

example : scanning.Checked scans Action.mk :=
  scanning.checked_of_check _ _ (by decide)

example : scanning.checkArithmeticCore
    (fun q b => if q = 0 then ⟨false, .left, q⟩ else scans q b) Action.mk = false := by decide

-- A distinct, symbolic register file. The omitted positive link is legal only
-- under a known-zero mask, and remains illegal for an increment.
private def links : SupportedRoutes String Bool where
  increment _ := true
  decrement _ := true
  success _ _ := false
  zero post dest := !post "input" && dest
  jump _ := false
  halt := true

example : links.check (fun _ => false) (.decNZ "input" true false) = true := by decide
example : links.check (fun _ => true) (.decNZ "input" true false) = false := by decide
example : links.check (fun _ => false) (.inc "input" false) = false := by decide

-- Access the post-mask and positive-branch facts without unfolding the checker.
example (routes : SupportedRoutes String Bool) (mask : String → Bool)
    (ok : routes.check mask (.decNZ "input" true false) = true)
    (allowed : mask "input" = true) : routes.success mask false = true :=
  ((routes.check_iff mask _).mp ok).2.2 allowed

example (routes : SupportedRoutes String Bool) (mask : String → Bool)
    (ok : routes.check mask (.inc "input" false) = true) :
    routes.success (OpenTuring.Store.set mask "input" true) false = true :=
  ((routes.check_iff mask _).mp ok).2

example {program : Program String Bool} {allowed : String → Bool} {s t : State String Bool}
    (edge : step (program.guardRegisters allowed) s = some t) :
    (program.guardRegisters allowed s.pc).UsesOnly allowed :=
  (checked_guardRegisters edge).2

example (program : Program String Bool) {accepts : Bool → Instruction String Bool → Prop}
    {target : Nat → Option Nat} {frame : State String Bool → Nat → Prop}
    (checked : ∀ s t, step program s = some t → accepts s.pc (program s.pc))
    (sound : DecoderStepSoundness accepts target frame) :
    OpenTuring.Machine.Simulation.ForwardSimulation (step program) target frame :=
  sound.forwardSimulation program checked

end PartialDecoderConsumer
