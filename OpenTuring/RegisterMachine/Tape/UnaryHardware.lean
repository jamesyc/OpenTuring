/-
Copyright (c) 2026 James Chang
Copyright 2026 Google LLC

Use of this source code is governed by an MIT-style
license that can be found in the LICENSE file or at
https://opensource.org/licenses/MIT.

SPDX-License-Identifier: MIT

-/
module

public import OpenTuring.RegisterMachine.Tape.UnaryRows

/-! The checked rows of the left-shifting unary arithmetic protocol. -/

@[expose] public section

namespace OpenTuring.RegisterMachine.UnaryProtocol

/-- State assignments and frame parameters for left-shifting unary register
arithmetic. Rows may share states when their required actions coincide. -/
structure Hardware (N R : Nat) : Type where
  root : Fin N
  copy0 : Fin N
  copy1 : Fin N
  delBegin : Fin N
  delTest : Fin N
  retS : Fin N
  retZ : Fin N
  gateArith : Fin N
  readSuccess : Fin N
  readZero : Fin N
  chainI : Nat → Fin N
  chainD : Nat → Fin N
  winWidth : Nat
  homeGuard : List Bool

namespace Hardware

universe u

variable {N R : Nat} {Row : Type u}
variable (hw : Hardware N R) (rows : Fin N → Bool → Row)
  (go : Bool → OpenTuring.Machine.Binary.Direction → Fin N → Row)

/-- Just the bases and selector scans, independent of all arithmetic rows. -/
structure ChainsChecked : Prop where
  chainIBase : hw.chainI 0 = hw.copy0
  chainDBase : hw.chainD 0 = hw.delBegin
  chainRows : ∀ j, 1 ≤ j → j ≤ R + 1 →
    rows (hw.chainI j) false = go false .left (hw.chainI (j - 1)) ∧
    rows (hw.chainI j) true = go true .left (hw.chainI j) ∧
    rows (hw.chainD j) false = go false .left (hw.chainD (j - 1)) ∧
    rows (hw.chainD j) true = go true .left (hw.chainD j)

/-- Fourteen arithmetic rows, without either return scanner. -/
structure CoreChecked : Prop where
  copy0Off : rows hw.copy0 false = go true .left hw.copy1
  copy0On : rows hw.copy0 true = go true .left hw.copy0
  copy1Off : rows hw.copy1 false = go true .right hw.delTest
  copy1On : rows hw.copy1 true = go false .left hw.copy0
  delBeginOff : rows hw.delBegin false = go false .right hw.readZero
  delBeginOn : rows hw.delBegin true = go true .left hw.delTest
  delTestOff : rows hw.delTest false = go false .right hw.retZ
  delTestOn : rows hw.delTest true = go false .right hw.retS
  gateOff : rows hw.gateArith false = go true .right hw.readSuccess
  gateOn : rows hw.gateArith true = go true .left hw.copy1
  returnSuccessOff : rows hw.retS false = go false .right hw.gateArith
  returnSuccessOn : rows hw.retS true = go true .left hw.retS
  returnZeroOff : rows hw.retZ false = go false .right hw.delBegin
  returnZeroOn : rows hw.retZ true = go true .right hw.retZ

/-- Required rows for selector scans and the arithmetic core. The row and
action constructors allow this check to be used with alternate tape APIs. -/
structure Checked : Prop where
  chains : hw.ChainsChecked rows go
  core : hw.CoreChecked rows go
  readSuccessOn : rows hw.readSuccess true = go true .right hw.readSuccess
  readZeroOn : rows hw.readZero true = go true .right hw.readZero

variable [DecidableEq Row]

def checkChains : Bool :=
  decide (hw.chainI 0 = hw.copy0) &&
  decide (hw.chainD 0 = hw.delBegin) &&
  (List.range (R + 1)).all (fun i =>
    let j := i + 1
    decide (rows (hw.chainI j) false = go false .left (hw.chainI (j - 1))) &&
    decide (rows (hw.chainI j) true = go true .left (hw.chainI j)) &&
    decide (rows (hw.chainD j) false = go false .left (hw.chainD (j - 1))) &&
    decide (rows (hw.chainD j) true = go true .left (hw.chainD j)))

/-- Check up to the handoff. No assumption is made about the two read states. -/
def checkArithmeticCore : Bool :=
  decide (rows hw.copy0 false = go true .left hw.copy1) &&
  decide (rows hw.copy0 true = go true .left hw.copy0) &&
  decide (rows hw.copy1 false = go true .right hw.delTest) &&
  decide (rows hw.copy1 true = go false .left hw.copy0) &&
  decide (rows hw.delBegin false = go false .right hw.readZero) &&
  decide (rows hw.delBegin true = go true .left hw.delTest) &&
  decide (rows hw.delTest false = go false .right hw.retZ) &&
  decide (rows hw.delTest true = go false .right hw.retS) &&
  decide (rows hw.gateArith false = go true .right hw.readSuccess) &&
  decide (rows hw.gateArith true = go true .left hw.copy1) &&
  decide (rows hw.retS false = go false .right hw.gateArith) &&
  decide (rows hw.retS true = go true .left hw.retS) &&
  decide (rows hw.retZ false = go false .right hw.delBegin) &&
  decide (rows hw.retZ true = go true .right hw.retZ)

/-- The original complete core includes both rightward read loops. -/
def checkCore : Bool :=
  hw.checkArithmeticCore rows go &&
  decide (rows hw.readSuccess true = go true .right hw.readSuccess) &&
  decide (rows hw.readZero true = go true .right hw.readZero)

/-- Check precisely the rows used by the protocol. -/
def check : Bool := hw.checkChains rows go && hw.checkCore rows go

theorem chainsChecked_of_checkChains (hChains : hw.checkChains rows go = true) :
    hw.ChainsChecked rows go := by
  unfold checkChains at hChains
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hChains
  have chainRows : ∀ j, 1 ≤ j → j ≤ R + 1 →
      rows (hw.chainI j) false = go false .left (hw.chainI (j - 1)) ∧
      rows (hw.chainI j) true = go true .left (hw.chainI j) ∧
      rows (hw.chainD j) false = go false .left (hw.chainD (j - 1)) ∧
      rows (hw.chainD j) true = go true .left (hw.chainD j) := by
    intro j positive bounded
    have entries := hChains.2 (j - 1) (by omega)
    have eq : j - 1 + 1 = j := by omega
    rw [eq] at entries
    exact ⟨entries.1.1.1, entries.1.1.2, entries.1.2, entries.2⟩
  exact ⟨hChains.1.1, hChains.1.2, chainRows⟩

theorem coreChecked_of_checkArithmeticCore (h : hw.checkArithmeticCore rows go = true) :
    hw.CoreChecked rows go := by
  simp only [checkArithmeticCore, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨copy0Off, copy0On⟩, copy1Off⟩, copy1On⟩,
      delBeginOff⟩, delBeginOn⟩, delTestOff⟩, delTestOn⟩, gateOff⟩, gateOn⟩,
      returnSuccessOff⟩, returnSuccessOn⟩, returnZeroOff⟩, returnZeroOn⟩
  exact ⟨copy0Off, copy0On, copy1Off, copy1On, delBeginOff, delBeginOn, delTestOff, delTestOn,
    gateOff, gateOn, returnSuccessOff, returnSuccessOn, returnZeroOff, returnZeroOn⟩

theorem checked_of_check (h : hw.check rows go = true) : hw.Checked rows go := by
  simp only [check, checkCore, Bool.and_eq_true, decide_eq_true_eq] at h
  have chains := hw.chainsChecked_of_checkChains rows go h.1
  have core := hw.coreChecked_of_checkArithmeticCore rows go h.2.1.1
  exact ⟨chains, core, h.2.1.2, h.2.2⟩

/-- Check a native binary machine's unary arithmetic rows. -/
def checkRows (actions : Rows (Fin N)) : Bool :=
  hw.check actions fun write direction next => ⟨write, direction, some next⟩

theorem checked_of_checkRows {actions : Rows (Fin N)} (h : hw.checkRows actions = true) :
    hw.Checked actions (fun write direction next => ⟨write, direction, some next⟩) :=
  hw.checked_of_check _ _ h

end Hardware
end OpenTuring.RegisterMachine.UnaryProtocol
