module
import OpenTuring.Machine.Simulation

set_option warningAsError true
assert_not_imported Mathlib Foundation.FirstOrder.Arithmetic.Basic

open OpenTuring.PartialRun OpenTuring.Machine.Simulation

private def countdown : Nat → Option Nat
  | 0 => none
  | n + 1 => some n

private def accumulate : Nat × Nat → Option (Nat × Nat)
  | (0, _) => none
  | (n + 1, result) => some (n, result + 1)

private theorem accumulator (total : Nat) :
    ResultSimulation countdown accumulate
      (fun remaining state => remaining = state.1 ∧ state.1 + state.2 = total)
      (fun remaining state => remaining = 0 ∧ state.2 = total) where
  halt := by
    rintro remaining ⟨left, result⟩ ⟨same, totalEq⟩ stopped
    cases remaining with
    | zero =>
      have leftZero : left = 0 := same.symm
      subst left
      exact ⟨0, (0, result), rfl, rfl, rfl, by simpa using totalEq⟩
    | succ n => cases stopped
  advance := by
    rintro remaining next ⟨left, result⟩ ⟨same, totalEq⟩ moved
    cases remaining with
    | zero => cases moved
    | succ n =>
      have nextEq : n = next := Option.some.inj moved
      subst next
      have leftEq : left = n + 1 := same.symm
      subst left
      exact ⟨1, (n, result + 1), by decide, rfl, rfl, by omega⟩

example : HaltsWith accumulate (3, 0) (fun finish => finish.2 = 3) := by
  have source : HaltsWith countdown 3 (fun finish => finish = 0) :=
    ⟨3, 0, rfl, rfl, rfl⟩
  exact ((accumulator 3).transfer (by constructor <;> rfl) source).mono
    (fun _ ⟨_, _, _, result⟩ => result)

example {S : Type u} {C : Type v} {D : Type w}
    {source : S → Option S} {middle : C → Option C} {target : D → Option D}
    {frame result : S → C → Prop} {nextFrame nextResult : C → D → Prop}
    (first : ResultSimulation source middle frame result)
    (second : ResultSimulation middle target nextFrame nextResult) :
    ResultSimulation source target
      (fun s d => ∃ c, frame s c ∧ nextFrame c d)
      (fun s d => ∃ c, result s c ∧ nextResult c d) := first.comp second

#print axioms OpenTuring.Machine.Simulation.ResultSimulation.transfer
#print axioms OpenTuring.Machine.Simulation.ResultSimulation.comp
