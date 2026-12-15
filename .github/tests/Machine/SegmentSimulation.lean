module
import OpenTuring.Machine.Simulation

set_option warningAsError true in
assert_not_imported OpenTuring.Machine.Packed Foundation.FirstOrder.Arithmetic.Basic

open OpenTuring.Machine.Simulation
open OpenTuring.PartialRun

private def next (s : Nat) : Option Nat := some (s + 1)
private def double (s t : Nat) : Prop := t = 2 * s

private theorem twice : SegmentSimulation next next double where
  halt := by
    intro s t _ stopped
    simp [next] at stopped
  advance := by
    intro s t c represented edge
    obtain rfl := Option.some.inj edge
    obtain rfl := represented
    refine ⟨2, 2 * s + 2, by decide, rfl, ?_⟩
    simp [double, Nat.mul_add]

example : ∃ n, 4 ≤ n ∧ advance next 0 n = some 4 := by
  obtain ⟨n, d, positive, ran, mid, left, right⟩ :=
    (twice.comp twice).advance (s := 0) (t := 1) (c := 0) ⟨0, rfl, rfl⟩ rfl
  change mid = 2 at left
  change d = 2 * mid at right
  subst mid
  obtain rfl : d = 4 := right
  have length : ∀ k : Nat, advance next 0 k = some k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [advance_succ, ih]; rfl
  have eq := Option.some.inj ((length n).symm.trans ran)
  exact ⟨n, by omega, ran⟩

-- Inlining a jump to a halt changes the terminal state and the elapsed time.
private def slow : Bool → Option Bool
  | false => some true
  | true => none

example : SegmentSimulation (fun _ => none) slow Eq := by
  apply SegmentSimulation.of_prefix
  intro x
  cases x
  · exact ⟨1, true, rfl, rfl⟩
  · exact ⟨0, true, rfl, rfl⟩
