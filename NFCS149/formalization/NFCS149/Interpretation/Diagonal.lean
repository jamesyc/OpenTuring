module
public import NFCS149.Calculus
public import OpenTuring.Calculus.Applicative.Selectors

/-! An exact semantic reduction of the seventh source row.

The interface here is only an application operation with equality testers. It
is not a construction from an NF model and asserts no NF+CS interpretation.
-/
@[expose] public section

namespace NFCS149.Interpretation.Diagonal

open NFCS149.Calculus
open OpenTuring.Calculus.Applicative

/-- A conditional numerical interpretation interface. Existence is not asserted. -/
structure TermInterpretation {V : Type u} (t : Tester V) where
  value : Nat → V
  zero : value 0 = t.base
  application : ∀ a b, value (I a b) = t.app (value a) (value b)
  header : ∀ a, 0 < a → value (H a) = t.test (value a)

namespace TermInterpretation

variable {V : Type u} {t : Tester V} (v : TermInterpretation t)

theorem first_value {a : Nat} (ha : 0 < a) :
    v.value (csFirst a) = t.first (v.value a) (v.value (csDiagonal a)) := by
  have hp : 0 < I a (I (csDiagonal a) 0) :=
    Nat.lt_of_lt_of_le ha (OpenTuring.Calculus.BinaryImplication.atom_left_le _ _)
  rw [csFirst, v.header _ hp, v.application, v.application, v.zero]
  rfl

theorem second_value {a : Nat} (ha : 0 < a) :
    v.value (csSecond a) = t.second (v.value a) (v.value (csDiagonal a)) := by
  have hp : 0 < I a (I (I (I a (csFirst a)) a) 0) :=
    Nat.lt_of_lt_of_le ha (OpenTuring.Calculus.BinaryImplication.atom_left_le _ _)
  rw [csSecond, v.header _ hp, v.application, v.application, v.application,
    v.application, v.first_value ha, v.zero]
  rfl

theorem left_value {a : Nat} (ha : 0 < a) (c : Nat) :
    v.value (csLeft a c) = t.left (v.value a) (v.value (csDiagonal a)) (v.value c) := by
  simp only [csLeft, v.application, v.first_value ha, v.second_value ha, Tester.left]

theorem right_value (a : Nat) {c : Nat} (hc : 0 < c) :
    v.value (csRight a c) = t.right (v.value (csDiagonal a)) (v.value c) := by
  rw [csRight, v.application, v.header _ hc]
  rfl

/-- The displayed reduction applies to the actual seventh numerical row terms,
provided the stated application and positive-header interpretation exists. -/
theorem row_equation_iff {a c : Nat} (ha : 0 < a) (hc : 0 < c) :
    v.value (csLeft a c) = v.value (csRight a c) ↔
      (t.Condition (v.value a) (v.value (csDiagonal a)) →
        t.right (v.value (csDiagonal a)) (v.value c) = t.app (v.value a) (v.value c)) ∧
      (¬t.Condition (v.value a) (v.value (csDiagonal a)) →
        t.right (v.value (csDiagonal a)) (v.value c) = t.failure) := by
  rw [v.left_value ha, v.right_value a hc]
  exact t.equation_iff _ _ _

end TermInterpretation


end NFCS149.Interpretation.Diagonal
