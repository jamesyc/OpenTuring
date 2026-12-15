module

public import NFCS149.Arithmetic
public import OpenTuring.RegisterMachine.Tape.OuterInstallation

/-! Installation of the initially absent outer register.

The exceptional decrement is proved directly from the literal transition
rows. It borrows one from the positive last existing register, installs an
encoded zero after that register, and returns through state 25. It does not
identify an absent register with an ordinary encoded zero.
-/

@[expose] public section
namespace NFCS149.Installation
open OpenTuring.Machine.Binary.Terminal
open OpenTuring.RegisterMachine.UnaryDecoder

/-- Four actual transitions create the outer zero block and the borrowed hole. -/
theorem borrow_local (L R : List Bool) (head : Int) :
    machine.zsteps 4 ⟨some 3, head, ⟨L, false, false :: true :: R⟩⟩ =
      ⟨some 25, head + 2, ⟨true :: false :: L, false, R⟩⟩ := by
  have a : machine.trans 3 false = .go false .right 26 := rfl
  have b : machine.trans 26 false = .go true .right 27 := rfl
  have c : machine.trans 27 true = .go false .left 25 := rfl
  have d : machine.trans 25 true = .go true .right 25 := rfl
  simp only [TM.zsteps_succ, TM.zsteps_zero, TM.zstep, a, b, c, d,
    Zipper.step, Zipper.write, Zipper.move, Zipper.moveRight, Zipper.moveLeft,
    List.headD_cons, List.tail_cons, displacement]
  exact ZConfig.ext rfl (by dsimp; omega) rfl

/-- The two-zero gate and first two padding cells are preserved by nine steps. -/
theorem gate_local (L R : List Bool) (head : Int) :
    machine.zsteps 9 ⟨some 25, head, ⟨L, false, false :: true :: true :: R⟩⟩ =
      ⟨some 25, head + 3, ⟨true :: false :: false :: L, true, R⟩⟩ := by
  have a : machine.trans 25 false = .go false .right 28 := rfl
  have b : machine.trans 28 false = .go false .left 29 := rfl
  have c : machine.trans 29 false = .go false .right 30 := rfl
  have d : machine.trans 30 false = .go false .right 29 := rfl
  have e : machine.trans 29 true = .go true .left 31 := rfl
  have f : machine.trans 31 false = .go false .left 45 := rfl
  have g : machine.trans 45 false = .go false .right 25 := rfl
  have h : machine.trans 28 true = .go true .right 25 := rfl
  simp only [TM.zsteps_succ, TM.zsteps_zero, TM.zstep, a, b, c, d, e, f, g, h,
    Zipper.step, Zipper.write, Zipper.move, Zipper.moveRight, Zipper.moveLeft,
    List.headD_cons, List.tail_cons, displacement]
  exact ZConfig.ext rfl (by dsimp; omega) rfl

/-- The two literal short runs and three scanner rows certify installation
for every admissible prefix and every positive saved value. -/
theorem installation : OuterInstallation machine hardware 25 28 where
  chains := hardware_chains_checked
  on := rfl
  off := rfl
  afterOff := rfl
  borrow L R head := ⟨4, borrow_local L R head⟩
  gate L R head := ⟨9, gate_local L R head⟩

theorem scan_safe : type_of% (@OuterInstallation.scan_safe _ _ _ _ _ _ installation) :=
  @OuterInstallation.scan_safe _ _ _ _ _ _ installation

theorem install_outer : type_of% installation.install_outer := installation.install_outer

/-- The physical W selector installs the eighth block after any six-register
prefix and positive saved-stack value, without changing the controller word. -/
theorem install_W (pre : List Nat) (six : pre.length = 6) (stack padding : Nat)
    (cur : Bool) (right : List Bool) (cap : Int) :
    ∃ k, 0 < k ∧ machine.steps k
      (Arithmetic.capFrame 24 cap (padding + 1) (pre ++ [stack + 1]) (cur :: right)).toConfig =
      (Arithmetic.controllerFrame 25 (cap + 1) (padding + 1)
        (pre ++ [stack, 0]) cur right).toConfig := by
  have run := install_outer pre stack padding cur right cap (by omega)
  simpa only [six, show hardware.chainD (6 + 3) = 24 from rfl] using run

end NFCS149.Installation
