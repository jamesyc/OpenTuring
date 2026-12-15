module

public import OpenTuring.Machine.Binary.Terminal.Zipper
public meta import OpenTuring.Machine.Binary.Terminal.Zipper
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Meta.Eval
public meta import Lean.Meta.Closure

namespace OpenTuring.Verification

open Lean Meta Elab Tactic OpenTuring.Machine.Binary.Terminal

public theorem joinZipper {n : Nat} (m : TM n) (i j : Nat) (x y z : ZConfig n)
    (left : m.zsteps i x = y) (right : m.zsteps j y = z) :
    m.zsteps (i + j) x = z := by rw [TM.zsteps_add, left, right]

private meta def configExpr {n : Nat} (c : ZConfig n) : Expr :=
  mkApp4 (mkConst ``ZConfig.mk) (toExpr n) (toExpr c.state) (toExpr c.head)
    (mkApp3 (mkConst ``Zipper.mk) (toExpr c.tape.left) (toExpr c.tape.cur) (toExpr c.tape.right))

private meta partial def proveRun {n : Nat} (bound : Nat) (machine advance : Expr)
    (run : Nat → ZConfig n → ZConfig n) (s : ZConfig n) (x : Expr) (k : Nat) :
    MetaM (ZConfig n × Expr × Expr) := do
  if k ≤ bound then
    let finish := run k s
    let z := configExpr finish
    let edge ← mkAuxTheorem (← mkEq (mkApp2 advance (toExpr k) x) z) (← mkEqRefl z)
    return (finish, z, edge)
  let i := (k / bound + 1) / 2 * bound
  let (middle, y, left) ← proveRun bound machine advance run s x i
  let (finish, z, right) ← proveRun bound machine advance run middle y (k - i)
  return (finish, z, mkAppN (mkConst ``joinZipper)
    #[toExpr n, machine, toExpr i, toExpr (k - i), x, y, z, left, right])

/-- Prove a closed `m.zsteps steps start = finish` by a balanced tree of
kernel-checked chunks. Evaluation only proposes intermediate configurations.
The head and all tape cells (including trailing blanks) are checked exactly. -/
elab "replay_zipper " chunk:num : tactic => do
  let bound := chunk.getNat
  if bound == 0 then throwErrorAt chunk "expected a positive chunk bound"
  liftMetaTactic fun goal => goal.withContext do
    let some (_, lhs, rhs) := (← instantiateMVars (← goal.getType)).eq?
      | throwError "expected m.zsteps steps start = finish"
    unless lhs.isAppOfArity ``TM.zsteps 4 do
      throwError "expected m.zsteps steps start = finish"
    let #[size, machine, count, initial] := lhs.getAppArgs | unreachable!
    let n ← unsafe evalExpr Nat (mkConst ``Nat) size
    let steps ← unsafe evalExpr Nat (mkConst ``Nat) count
    let start ← unsafe evalExpr (ZConfig n) (mkApp (mkConst ``ZConfig) size) initial
    let advance := mkApp2 (mkConst ``TM.zsteps) size machine
    let run ← unsafe evalExpr (Nat → ZConfig n → ZConfig n) (← inferType advance) advance
    let (_, finish, proof) ← proveRun bound machine advance run start initial steps
    unless ← withTransparency .all (isDefEq finish rhs) do
      throwError "replay endpoint does not match the goal"
    goal.assign proof
    pure []

end OpenTuring.Verification
