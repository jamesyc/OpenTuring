module
public import ZF159
public import Turing.Theory.ZF.Independence.NumericalBounds

@[expose] public section
namespace ZF159
open Turing.Theory.ZF

/-- The raw membership formula of the closed finite conjunction. -/
noncomputable abbrev upperBound (n : Nat) [NeZero n] (b : Nat) :=
  (Turing.SetTheory.Arithmetic.upperBound n b).formula

theorem numerical_bound_of_consistent {n : Nat} [NeZero n] (size : 159 ≤ n)
    (consistent : Consistent) (b : Nat) : ¬ Provable (upperBound n b) :=
  numerical_bound_of_unprovable_nonhalting machine nonhalting (negative_of_consistent consistent) size b

/-- No standard numerical bound is provable at or above this state count. -/
theorem numerical_bound_unprovable {n : Nat} [NeZero n] (size : 159 ≤ n) (b : Nat) :
    ¬ Provable (upperBound n b) :=
  numerical_bound_of_unprovable_nonhalting machine nonhalting unprovable_nonhalting_sentence size b

end ZF159
