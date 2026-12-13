module
import OpenTuring.Logic.Membership

open OpenTuring.Logic.Membership

example (p : Formula) (n : Nat) (bounded : Bound p n) : Bound (.and p p) n :=
  ⟨bounded, bounded⟩

set_option warningAsError true in
assert_not_imported Mathlib Foundation.FirstOrder.Arithmetic.Basic OpenTuring.Theory.ZF.Axioms
