/-
Copyright (c) 2026 James Chang
Copyright 2026 Google LLC

Use of this source code is governed by an MIT-style
license that can be found in the LICENSE file or at
https://opensource.org/licenses/MIT.

SPDX-License-Identifier: MIT

-/
module

public import OpenTuring.Machine.Binary.Terminal
public import OpenTuring.RegisterMachine.Tape.UnaryProtocol
public import OpenTuring.RegisterMachine.Tape.UnaryHardware

/-! Physical register protocol for binary tapes with explicit terminal rows. -/

@[expose] public section

namespace OpenTuring.RegisterMachine.UnaryDecoder

open OpenTuring.Machine.Binary.Terminal OpenTuring.RegisterMachine.UnaryFrame

section LeftShiftArithGadgets

variable {N : ℕ} (M : TM N)

open OpenTuring.RegisterMachine

private def nativeRows : UnaryProtocol.Rows (Fin N) := fun q bit =>
  let action := M.trans q bit
  ⟨action.write, action.dir, action.next⟩

private def native (z : ZConfig N) : OpenTuring.Machine.Binary.Zipper (Option (Fin N)) :=
  ⟨z.state, z.head, z.tape.left, z.tape.cur, z.tape.right⟩

private def legacy (z : OpenTuring.Machine.Binary.Zipper (Option (Fin N))) : ZConfig N :=
  ⟨z.state, z.position, ⟨z.left, z.head, z.right⟩⟩

private theorem legacy_native (z : ZConfig N) : legacy (native z) = z := by
  rcases z with ⟨_, _, ⟨_, _, _⟩⟩
  rfl

private theorem legacy_frame (q : Fin N) (head : Int) (L : List Bool) (cur : Bool) (R : List Bool) :
    legacy (UnaryProtocol.frame q head (L, cur, R)) = ⟨some q, head, ⟨L, cur, R⟩⟩ := rfl

private theorem native_step (z : ZConfig N) :
    native (M.zstep z) = UnaryProtocol.replayStep (nativeRows M) (native z) := by
  rcases z with ⟨state, position, tape⟩
  cases state with
  | none => rfl
  | some q =>
    cases h : (M.trans q tape.cur).dir <;>
      simp [native, nativeRows, UnaryProtocol.replayStep,
        OpenTuring.Machine.Binary.Zipper.applyAction, TM.zstep, h, Int.sub_eq_add_neg]

private theorem native_replay (k : Nat) (z : ZConfig N) :
    native (M.zsteps k z) = UnaryProtocol.replay (nativeRows M) k (native z) := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih => rw [TM.zsteps_succ, UnaryProtocol.replay_succ, ih, native_step]

private theorem row_left {q next : Fin N} {read write : Bool}
    (h : M.trans q read = Transition.go write .left next) :
    nativeRows M q read = ⟨write, .left, some next⟩ := by simp [nativeRows, h]

private theorem row_right {q next : Fin N} {read write : Bool}
    (h : M.trans q read = Transition.go write .right next) :
    nativeRows M q read = ⟨write, .right, some next⟩ := by simp [nativeRows, h]

private theorem native_rightPrefix (q : Fin N) (head : Int) (L xs : List Bool)
    (cur : Bool) (R : List Bool) :
    native (⟨some q, head, Zipper.withRightPrefix L xs cur R⟩ : ZConfig N) =
      UnaryProtocol.frame q head (UnaryProtocol.withRightPrefix L xs cur R) := by
  cases xs <;> rfl

private theorem dropLast_registerLeft (base : List Bool) (registers : List Nat) :
    (base ++ [false] ++ registerBits registers []).dropLast ++ [false] =
      base ++ [false] ++ registerBits registers [] := by
  induction registers generalizing base with
  | nil => simp [registerBits]
  | cons reg regs ih =>
    simpa only [registerBits_cons, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using
      ih (base ++ [false] ++ List.replicate (reg + 1) true)

/-- Leftward register-selector chain scan (`chain (pre.length + 1) → chain 0`):
starting at `chain (pre.length + 1)` on the second gate `false` (with `registerBits pre []` followed by
`nextCur :: L` to its left), scans left across `0` and all `pre` registers to land in `chain 0`
on `nextCur`. -/
theorem zsteps_chainScan (chain : ℕ → Fin N) (maxJ : ℕ)
    (h0 : ∀ j, 1 ≤ j → j ≤ maxJ → M.trans (chain j) false = Transition.go false .left (chain (j - 1)))
    (h1 : ∀ j, 1 ≤ j → j ≤ maxJ → M.trans (chain j) true = Transition.go true .left (chain j))
    (pre : List ℕ) (hbound : pre.length + 1 ≤ maxJ)
    (L R : List Bool) (nextCur : Bool) (head : ℤ) :
    ∃ k : ℕ, 0 < k ∧
      M.zsteps k ⟨some (chain (pre.length + 1)), head,
        ⟨registerBits pre (nextCur :: L), false, R⟩⟩ =
      ⟨some (chain 0), head - 1 - (registerBits pre []).length,
        ⟨L, nextCur, (registerBits pre []).reverse ++ false :: R⟩⟩ := by
  obtain ⟨k, positive, run⟩ := UnaryProtocol.chainScan (nativeRows M) chain maxJ
    (fun j lower upper => row_left M (h0 j lower upper))
    (fun j lower upper => row_left M (h1 j lower upper)) pre hbound L R nextCur head
  refine ⟨k, positive, ?_⟩
  change UnaryProtocol.replay (nativeRows M) k
    (native ⟨some (chain (pre.length + 1)), head, ⟨registerBits pre (nextCur :: L), false, R⟩⟩) =
    _ at run
  rw [← native_replay M] at run
  simpa only [legacy_native, legacy_frame] using congrArg legacy run

/-- **Universal 4-State Leftward-Shift Return Bubble (`retS`, `gateArith`, `copy1`, `delTest`)**:
shared by BOTH `INC` AND `DEC > 0`! Bubbles a single `false` hole rightward across any
`SafeRight xs` segment all the way to the `[false, false]` gate, shifting the entire `[false,
false]`
gate + `xs` 1 cell LEFT and exiting in `readSuccess` at `head + xs.length + 2` on `nextCur :: R`! -/
theorem zsteps_bubbleZeroRight (retS gateArith copy1 delTest readSuccess : Fin N)
    (hretS0 : M.trans retS false = Transition.go false .right gateArith)
    (hretS1 : M.trans retS true = Transition.go true .left retS)
    (hgate0 : M.trans gateArith false = Transition.go true .right readSuccess)
    (hgate1 : M.trans gateArith true = Transition.go true .left copy1)
    (hcopy1_0 : M.trans copy1 false = Transition.go true .right delTest)
    (hdelT1 : M.trans delTest true = Transition.go false .right retS)
    {xs : List Bool} (hsafe : SafeRight xs)
    (L R : List Bool) (nextCur : Bool) (head : ℤ) :
    ∃ k : ℕ, 0 < k ∧
      M.zsteps k ⟨some retS, head,
        Zipper.withRightPrefix (false :: L) xs false (false :: nextCur :: R)⟩ =
      ⟨some readSuccess, head + xs.length + 2,
        ⟨true :: false :: false :: (xs.reverse ++ L), nextCur, R⟩⟩ := by
  obtain ⟨k, positive, run⟩ := UnaryProtocol.bubbleZeroRight (nativeRows M)
    retS gateArith copy1 delTest readSuccess (row_right M hretS0) (row_left M hretS1)
    (row_right M hgate0) (row_left M hgate1) (row_right M hcopy1_0) (row_right M hdelT1)
    hsafe L R nextCur head
  refine ⟨k, positive, ?_⟩
  rw [← native_rightPrefix, ← native_replay M] at run
  simpa only [legacy_native, legacy_frame] using congrArg legacy run

/-- **Leftward Copy-Shift + Return Bubble (`copy0`, `copy1`, `delTest`, `retS`, `gateArith`)**:
used by `INC`! Starting in `copy1` on `registerBits post []` (with `true :: xs ++ [false, false] ++ nextCur
:: R`
on the right, `SafeRight xs`), shifts `post` 1 cell left into the blank exterior and bubbles back
to `readSuccess` at `head + xs.length + 4` with `registerBits` updated! -/
theorem zsteps_copyShiftAndReturn (copy0 copy1 delTest retS gateArith readSuccess : Fin N)
    (hcopy0_0 : M.trans copy0 false = Transition.go true .left copy1)
    (hcopy0_1 : M.trans copy0 true = Transition.go true .left copy0)
    (hcopy1_0 : M.trans copy1 false = Transition.go true .right delTest)
    (hcopy1_1 : M.trans copy1 true = Transition.go false .left copy0)
    (hdelT1 : M.trans delTest true = Transition.go false .right retS)
    (hretS0 : M.trans retS false = Transition.go false .right gateArith)
    (hretS1 : M.trans retS true = Transition.go true .left retS)
    (hgate0 : M.trans gateArith false = Transition.go true .right readSuccess)
    (hgate1 : M.trans gateArith true = Transition.go true .left copy1)
    (post : List ℕ) {xs : List Bool} (hsafe : SafeRight xs)
    (R : List Bool) (nextCur : Bool) (head : ℤ) :
    ∃ k : ℕ, 0 < k ∧
      (M.zsteps k ⟨some copy1, head,
        ⟨(registerBits post []).tail, (registerBits post []).headD false,
          true :: (xs ++ false :: false :: nextCur :: R)⟩⟩).toConfig =
      (⟨some readSuccess, head + xs.length + 4,
        ⟨true :: false :: false :: (xs.reverse ++ [true, false] ++ registerBits post []), nextCur,
          R⟩⟩ : ZConfig N).toConfig := by
  obtain ⟨k, positive, run⟩ := UnaryProtocol.copyShiftAndReturn (nativeRows M)
    copy0 copy1 delTest retS gateArith readSuccess (row_left M hcopy0_0) (row_left M hcopy0_1)
    (row_right M hcopy1_0) (row_left M hcopy1_1) (row_right M hdelT1)
    (row_right M hretS0) (row_left M hretS1) (row_right M hgate0) (row_left M hgate1)
    post hsafe R nextCur head
  let L := true :: false :: false :: (xs.reverse ++ [true, false] ++ registerBits post [])
  change UnaryProtocol.replay (nativeRows M) k
    (native ⟨some copy1, head,
      ⟨(registerBits post []).tail, (registerBits post []).headD false,
        true :: (xs ++ false :: false :: nextCur :: R)⟩⟩) =
    UnaryProtocol.frame readSuccess (head + xs.length + 4) (L.dropLast, nextCur, R) at run
  rw [← native_replay M] at run
  refine ⟨k, positive, ?_⟩
  have canonical := congrArg (fun z => (legacy z).toConfig) run
  simp only [legacy_native, legacy_frame] at canonical
  rw [canonical]
  refine Config.ext rfl rfl ?_
  have trailing : L.dropLast ++ [false] = L := by
    simpa only [L, List.append_assoc, List.cons_append, List.singleton_append, List.nil_append] using
      dropLast_registerLeft (true :: false :: false :: (xs.reverse ++ [true])) post
  change (⟨L.dropLast, nextCur, R⟩ : Zipper).toTape _ = (⟨L, nextCur, R⟩ : Zipper).toTape _
  conv_rhs => rw [← trailing]
  simpa only [List.replicate_one, List.replicate_zero, List.append_nil] using
    (Zipper.toTape_append_replicate_false L.dropLast R nextCur 1 0
      (head + xs.length + 4)).symm

/-- **Zero-Branch Rightward Return (`retZ`, `delBegin`, `delTest`)**:
used by `DEC = 0`! Starting in `retZ` on `xs ++ [false, false] ++ nextCur :: R` (`SafeRight xs`)
with any `L`, returns right across `xs` (leaving every cell untouched!) to enter `readZero` at
`head + xs.length + 2` on `nextCur :: R`! -/
theorem zsteps_decZeroReturn (retZ delBegin delTest readZero : Fin N)
    (hretZ0 : M.trans retZ false = Transition.go false .right delBegin)
    (hretZ1 : M.trans retZ true = Transition.go true .right retZ)
    (hdelB0 : M.trans delBegin false = Transition.go false .right readZero)
    (hdelB1 : M.trans delBegin true = Transition.go true .left delTest)
    (hdelT0 : M.trans delTest false = Transition.go false .right retZ)
    {xs : List Bool} (hsafe : SafeRight xs)
    (L R : List Bool) (nextCur : Bool) (head : ℤ) :
    ∃ k : ℕ, 0 < k ∧
      M.zsteps k ⟨some retZ, head,
        Zipper.withRightPrefix L xs false (false :: nextCur :: R)⟩ =
      ⟨some readZero, head + xs.length + 2,
        ⟨false :: false :: (xs.reverse ++ L), nextCur, R⟩⟩ := by
  obtain ⟨k, positive, run⟩ := UnaryProtocol.decZeroReturn (nativeRows M)
    retZ delBegin delTest readZero (row_right M hretZ0) (row_right M hretZ1)
    (row_right M hdelB0) (row_left M hdelB1) (row_right M hdelT0) hsafe L R nextCur head
  refine ⟨k, positive, ?_⟩
  rw [← native_rightPrefix, ← native_replay M] at run
  simpa only [legacy_native, legacy_frame] using congrArg legacy run

end LeftShiftArithGadgets

/-- State assignments for the left-shifting arithmetic protocol. -/
abbrev LeftShiftArithHW := OpenTuring.RegisterMachine.UnaryProtocol.Hardware

namespace LeftShiftArithHW

abbrev checkArithHW {N R : Nat} (M : TM N) (hw : LeftShiftArithHW N R) : Bool :=
  OpenTuring.RegisterMachine.UnaryProtocol.Hardware.check hw M.trans Transition.go

theorem checked {N R : Nat} (M : TM N) (hw : LeftShiftArithHW N R)
    (h : hw.checkArithHW M = true) : OpenTuring.RegisterMachine.UnaryProtocol.Hardware.Checked hw M.trans Transition.go :=
  OpenTuring.RegisterMachine.UnaryProtocol.Hardware.checked_of_check hw M.trans Transition.go h

end LeftShiftArithHW

end OpenTuring.RegisterMachine.UnaryDecoder
