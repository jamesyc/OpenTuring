module
import OpenTuring.Logic.Membership.CompactNumeralSize

open OpenTuring.Logic.Membership
open UncheckedSetFormula

-- These are syntax identities only for the two base cases.
example (a : Nat) : compactNumeral 0 a = numeral 0 a := rfl
example (a : Nat) : compactNumeral 1 a = numeral 1 a := rfl
example : (compactNumeral 2 0 1).nodes = 29 := rfl
example : (compactNumeral 3 0 1).nodes = 43 := rfl
example : (compactNumeral (2 ^ 24 - 1) 0 1).nodes = 593 := by decide +kernel
example : (numeral (2 ^ 24 - 1) 0 1).nodes = 234881014 := by rw [nodes_numeral]

-- No extensionality or internal arithmetic hypotheses.
example {V : Type u} (E : V → V → Prop) (env : Nat → V) (default : V)
    (n a d : Nat) (ha : a < d) :
    holds E (compactNumeral n a) d env default ↔ holds E (numeral n a) d env default :=
  holds_compactNumeral_iff_numeral n ha

-- The successor of zero is not unique: 1 and 2 have the same members.
-- Only the branch through 1 reaches 3.
private def fork (x y : Fin 4) : Prop := (x = 0 ∧ y ≠ 0) ∨ (x = 1 ∧ y = 3)

example : fork 0 1 ∧ fork 0 2 ∧ (∀ x, fork x 1 ↔ fork x 2) := by
  unfold fork
  exact ⟨by decide, by decide, fun x => by omega⟩

example : (ScopedFormula.compactNumeral 2 (Level.newest 0)).eval fork (fun _ => 3) := by
  rw [ScopedFormula.eval_compactNumeral]
  exact ⟨1, ⟨0, fun x => by unfold fork; omega, fun x => by unfold fork; omega⟩,
    fun x => by unfold fork; omega⟩

-- The finite ordinal 3 supports the guarded two-step numeral without
-- containing an omega object.
example : (ScopedFormula.compactNumeral 2 (Level.newest 0)).eval
    (fun x y : Fin 3 => x < y) (fun _ => 2) := by
  rw [ScopedFormula.eval_compactNumeral]
  exact ⟨1, ⟨0, fun x => by omega, fun x => by omega⟩, fun x => by omega⟩

example : ¬ (ScopedFormula.compactNumeral 3 (Level.newest 0)).eval
    (fun x y : Fin 3 => x < y) (fun _ => 2) := by
  rw [ScopedFormula.eval_compactNumeral]
  rintro ⟨z, ⟨y, ⟨x, _, xy⟩, yz⟩, last⟩
  have hxy := (xy x).mpr (Or.inr rfl)
  have hyz := (yz y).mpr (Or.inr rfl)
  have hz := (last z).mpr (Or.inr rfl)
  omega
