module
import OpenTuring.Machine.Binary.Terminal.PackChecked

set_option warningAsError true

assert_not_imported Foundation.FirstOrder.Arithmetic.Basic OpenTuring.Theory.ZF.Axioms

open OpenTuring.Machine
open OpenTuring.Machine.Binary.Terminal

-- Both moves and symbols occur; the second move enters terminal state 2.
private def native : TM 2 where
  trans q _ := if q.val = 0 then .go true .right 1 else .halt false .left

private def packed : Packed.Machine ⟨2⟩ := Packed.Machine.ofLiteral ⟨2⟩ 2 34935

private theorem agrees : PackedAgreement native packed := ⟨rfl, by decide⟩

private theorem first : OpenTuring.PartialRun.advance (Packed.step packed)
    (ZConfig.init (N := 2)).pack 1 = some ⟨1, 1, 0⟩ := rfl

private theorem finalMove : OpenTuring.PartialRun.advance (Packed.step packed)
    (ZConfig.init (N := 2)).pack 2 = some ⟨2, 0, 1⟩ := rfl

example : (native.zsteps 2 ZConfig.init).pack = ⟨2, 0, 1⟩ :=
  agrees.replay finalMove

-- The terminal action has occurred before the packed step becomes undefined.
example : Packed.step packed ⟨2, 0, 1⟩ = none := rfl

-- The totalized correspondence stutters only after that terminal action.
example : (native.zsteps 3 ZConfig.init).pack = ⟨2, 0, 1⟩ := by
  rw [agrees.steps]
  rfl

example {k : Nat} (bound : k ≤ 1) : ¬ native.HaltsIn k Config.init :=
  agrees.prefix_not_halted first (by decide) bound

example (z : ZConfig 2) (ticks : Nat) :
    (native.zsteps ticks z).pack = (totalPackedStep packed)^[ticks] z.pack :=
  agrees.steps z ticks

-- The terminal row keeps a nonzero write and right movement.
private def terminalRight : TM 2 where
  trans _ _ := .halt true .right

private def terminalPacked : Packed.Machine ⟨2⟩ := Packed.Machine.ofLiteral ⟨2⟩ 2 48059

private theorem terminalPacked_ok : terminalRight.toPacked? ⟨2⟩ = .ok terminalPacked := rfl

example : terminalPacked.table.Canonical 4 := (TM.toPacked?_correct terminalPacked_ok).2

example : (terminalRight.zsteps 1 ZConfig.init).pack = ⟨2, 1, 0⟩ :=
  (TM.toPacked?_correct terminalPacked_ok).1.replay rfl

example : terminalRight.toPacked? ⟨1⟩ = .error ⟨0, 2, 2⟩ := rfl
