module
import OpenTuring.Calculus.Detachment

set_option warningAsError true

assert_not_imported Foundation.FirstOrder.Arithmetic.Basic OpenTuring.Theory.ZF.Axioms

open OpenTuring.Calculus.Detachment

-- Derivation soundness applies to a caller's semantics, including Prop itself.
example {p : Prop} (h : Derived (fun p q : Prop => p → q) (fun p => p) p) : p :=
  h.sound (fun h => h) (fun h p => h p)

private inductive Expr where
  | atom (label : Nat)
  | imp (antecedent consequent : Expr)

private def proved (p : Expr) : Prop := p = .atom 1

-- An administrative header may be safe without being a proved formula.
example : Safe Expr.imp (.atom 0) proved (.imp (.atom 0) (.atom 1)) :=
  .header (.proof rfl)

example : ¬ proved (.imp (.atom 0) (.atom 1)) := by
  intro h
  cases h

-- Atomic values cannot hide an administrative header.
example {label : Nat} (safe : Safe Expr.imp (.atom 0) proved (.atom label)) :
    label = 1 := by
  have original : proved (.atom label) :=
    safe.proved_of_atomic (atomic := fun x => ∃ n, x = .atom n)
      (by rintro x ⟨n, impossible⟩; cases impossible) ⟨label, rfl⟩
  cases original
  rfl
