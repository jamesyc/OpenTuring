module
public import OpenTuring.Calculus.Applicative.BooleanExpressions

/-! Characteristic expressions for Boolean operations and quantification.
Their output can be moved to any relative integer level, using represented
constant functions upward and a separating argument downward.
-/
@[expose] public section

namespace OpenTuring.Calculus.Applicative.Stratified
open Splitting
open OpenTuring.Logic.Membership (pushValue)

structure Characteristic {A : Type u} {s : Signature A} (tester : BooleanTester s.app)
    {types : Nat → Int} {level : Int} (P : (Nat → A) → Prop)
    (expr : Expression s types level) : Prop where
  truth : ∀ env, expr.eval env = tester.truth ↔ P env
  boolean : ∀ env, expr.eval env = tester.truth ∨ expr.eval env = tester.falsity

namespace Characteristic
variable {A : Type u} {s : Signature A} {tester : BooleanTester s.app}
variable {types : Nat → Int} {level : Int} {P Q : (Nat → A) → Prop}
variable {expr : Expression s types level}

theorem congr (h : Characteristic tester P expr) (same : ∀env, P env ↔ Q env) :
    Characteristic tester Q expr := ⟨fun env => (h.truth env).trans (same env),h.boolean⟩

theorem cast (h : Characteristic tester P expr) {target : Int} (same : level = target) :
    Characteristic tester P (expr.cast same) := by cases same; exact h

theorem equality (laws : PositiveLaws s Eq) (x y : Expression s types level) :
    Characteristic tester (fun env => x.eval env = y.eval env) (Expression.equality tester x y) :=
  ⟨fun env => Expression.equality_truth_iff laws tester env x y,
    fun env => Expression.equality_boolean laws tester env x y⟩

theorem true_constant :
    Characteristic tester (fun _ => True) (Expression.constant (s := s) (types := types) level tester.truth) :=
  ⟨fun _ => ⟨fun _ => trivial,fun _ => rfl⟩,fun _ => .inl rfl⟩

theorem false_constant :
    Characteristic tester (fun _ => False) (Expression.constant (s := s) (types := types) level tester.falsity) :=
  ⟨fun _ => ⟨fun h => tester.different h.symm,False.elim⟩,fun _ => .inr rfl⟩

theorem not_characteristic (laws : PositiveLaws s Eq) (h : Characteristic tester P expr) :
    Characteristic tester (fun env => ¬P env)
      (Expression.equality tester expr (Expression.constant level tester.falsity)) := by
  apply (equality laws expr (Expression.constant level tester.falsity)).congr
  intro env
  change expr.eval env = tester.falsity ↔ ¬P env
  constructor
  · intro no yes
    exact tester.different ((h.truth env).mpr yes |>.symm.trans no)
  · intro no
    rcases h.boolean env with yes | false
    · exact False.elim (no ((h.truth env).mp yes))
    · exact false

/-- Boolean values can be raised without moving any free-variable types. -/
theorem up (laws : PositiveLaws s Eq) (h : Characteristic tester P expr) :
    Characteristic tester P
      (Expression.equality tester expr.lift (Expression.constant (level+1) (K s tester.truth))) := by
  apply (equality laws _ _).congr
  intro env
  rw [Expression.eval_lift laws,Expression.eval_constant]
  exact ⟨fun same => (h.truth env).mp (Splitting.k_inj laws same),
    fun hp => congrArg (K s) ((h.truth env).mpr hp)⟩

/-- Application at one distinguishing argument moves a Boolean value down. -/
theorem down (laws : PositiveLaws s Eq) (d : A)
    (different : s.app tester.truth d ≠ s.app tester.falsity d)
    {expr : Expression s types (level+1)} (h : Characteristic tester P expr) :
    Characteristic tester P (Expression.equality tester
      (expr.app (Expression.constant level d)) (Expression.constant level (s.app tester.truth d))) := by
  apply (equality laws _ _).congr
  intro env
  simp only [Expression.eval_app,Expression.eval_constant]
  constructor
  · intro same
    rcases h.boolean env with yes | no
    · exact (h.truth env).mp yes
    · rw [no] at same
      exact False.elim (different same.symm)
  · intro hp
    rw [(h.truth env).mpr hp]

/-- Repeated raising is a finite construction. -/
theorem raise (laws : PositiveLaws s Eq) (h : Characteristic tester P expr) (n : Nat) :
    ∃ result : Expression s types (level+(n : Int)), Characteristic tester P result := by
  induction n with
  | zero => exact ⟨expr.cast (by omega),h.cast _⟩
  | succ n ih =>
    obtain ⟨result,correct⟩ := ih
    have next := up laws correct
    exact ⟨_,next.cast (by omega)⟩

/-- Repeated lowering is also finite; no external function abstraction occurs. -/
theorem lower (laws : PositiveLaws s Eq) (d : A)
    (different : s.app tester.truth d ≠ s.app tester.falsity d)
    (h : Characteristic tester P expr) (n : Nat) :
    ∃ result : Expression s types (level-(n : Int)), Characteristic tester P result := by
  induction n with
  | zero => exact ⟨expr.cast (by omega),h.cast _⟩
  | succ n ih =>
    obtain ⟨result,correct⟩ := ih
    have shifted := correct.cast (target := (level-((n+1 : Nat) : Int))+1) (by omega)
    have next := down laws d different shifted
    exact ⟨_,next⟩

/-- Every desired relative output level is reachable by these proved operations. -/
theorem relocate (laws : PositiveLaws s Eq) (d : A)
    (different : s.app tester.truth d ≠ s.app tester.falsity d)
    (h : Characteristic tester P expr) (target : Int) :
    ∃ result : Expression s types target, Characteristic tester P result := by
  by_cases higher : level ≤ target
  · obtain ⟨result,correct⟩ := raise laws h (target-level).toNat
    have same : level + ((target-level).toNat : Int) = target := by omega
    exact ⟨result.cast same,correct.cast same⟩
  · obtain ⟨result,correct⟩ := lower laws d different h (level-target).toNat
    have same : level - ((level-target).toNat : Int) = target := by omega
    exact ⟨result.cast same,correct.cast same⟩

/-- A characteristic expression for conjunction, initially three levels above
the input Booleans. Relocation can then give any requested output level. -/
theorem and_characteristic (laws : PositiveLaws s Eq) {left right : Expression s types level}
    (hp : Characteristic tester P left) (hq : Characteristic tester Q right) :
    Characteristic tester (fun env => P env ∧ Q env)
      (Expression.equality tester (Expression.churchPair left right)
        (Expression.churchPair (Expression.constant level tester.truth) (Expression.constant level tester.truth))) := by
  apply (equality laws _ _).congr
  intro env
  rw [Expression.churchPair_eq_iff laws]
  simp only [Expression.eval_constant]
  exact and_congr (hp.truth env) (hq.truth env)

/-- Equality of represented characteristic functions expresses universal
quantification at the bound variable's type. -/
theorem all_characteristic (laws : PositiveLaws s Eq)
    {P : (Nat → A) → Prop} {body : Expression s (pushValue types level) level}
    (h : Characteristic tester P body) :
    Characteristic tester (fun env => ∀x, P (pushValue env x))
      (Expression.equality tester body.lambda (Expression.constant (level+1) (K s tester.truth))) := by
  apply (equality laws _ _).congr
  intro env
  simp only [Expression.eval_constant]
  constructor
  · intro same x
    apply (h.truth _).mp
    have value := congrArg (fun code => s.app code x) same
    rwa [Expression.eval_lambda laws,laws.k] at value
  · intro every
    apply Splitting.extensional laws
    intro x
    rw [Expression.eval_lambda laws,laws.k]
    exact (h.truth _).mpr (every x)

end Characteristic

/-- Nontrivial truth values are separated at an actual application argument. -/
theorem BooleanTester.distinguishing_argument {A : Type u} {s : Signature A}
    (tester : BooleanTester s.app) (laws : PositiveLaws s Eq) :
    ∃ d, s.app tester.truth d ≠ s.app tester.falsity d := by
  classical
  apply Classical.byContradiction
  intro absent
  apply tester.different
  apply Splitting.extensional laws
  intro x
  apply Classical.byContradiction
  intro unequal
  exact absent ⟨x,unequal⟩

end OpenTuring.Calculus.Applicative.Stratified
