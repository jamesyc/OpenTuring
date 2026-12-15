module
import OpenTuring.Calculus.BinaryImplication

set_option warningAsError true

assert_not_imported Foundation.FirstOrder.Arithmetic.Basic OpenTuring.Theory.ZF.Axioms

open OpenTuring.Calculus.BinaryImplication
open OpenTuring.Calculus.Detachment

-- Operand order is part of the public code convention.
example : atom 0 1 = 2 := rfl
example : atom 1 0 = 4 := rfl
example : imp 0 0 = 1 := rfl
example : imp 0 1 = 3 := rfl

example (a b c d : Nat) : atom a b ≠ imp c d := atom_ne_imp a b c d

-- Holds includes a numeric guard; it is not unrestricted Boolean implication.
example : ¬ Holds (fun _ _ => True) (imp 0 1) := not_holds_three _
example (relation : Nat → Nat → Prop) : ¬ Holds relation 1 := not_holds_one relation

example {relation : Nat → Nat → Prop} {a b : Nat}
    (conditional : Holds relation (imp a b)) (antecedent : Holds relation a) :
    Holds relation b := holds_mp conditional antecedent

-- A stored header is allowed even when its numeric code fails Holds.
example : Safe imp 0 (fun n => n = 0) 1 := by
  change Safe imp 0 (fun n => n = 0) (imp 0 0)
  exact .header (.proof rfl)

example {a b : Nat} (wellFormed : Shape (imp a b)) : a % 2 = 0 ∧ Shape b :=
  wellFormed.imp_inv
