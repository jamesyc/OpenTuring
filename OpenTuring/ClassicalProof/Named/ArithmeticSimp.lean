module

import Std

/-! The named syntax uses numerical variable offsets. These scoped
simplification rules use cancellation so that rewriting equalities between
offsets does not introduce classical choice into a syntactic derivation. -/

@[expose] public section
namespace OpenTuring.ClassicalProof.Named.ArithmeticSimp

-- These rules take precedence over the general ordered-monoid simp rules on Nat.
@[scoped simp 20000] theorem add_eq_self {a b : Nat} : a + b = a ↔ b = 0 := by
  have h : a + b = a + 0 ↔ b = 0 := Nat.add_left_cancel_iff
  simpa only [Nat.add_zero] using h

@[scoped simp 20000] theorem self_eq_add {a b : Nat} : a = a + b ↔ b = 0 :=
  eq_comm.trans add_eq_self

@[scoped simp 20000] theorem add_eq_right {a b : Nat} : a + b = b ↔ a = 0 := by
  rw [Nat.add_comm]
  exact add_eq_self

@[scoped simp 20000] theorem right_eq_add {a b : Nat} : b = a + b ↔ a = 0 :=
  eq_comm.trans add_eq_right

end OpenTuring.ClassicalProof.Named.ArithmeticSimp
