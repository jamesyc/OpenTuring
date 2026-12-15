module
public import OpenTuring.Calculus.Applicative.StratifiedAbstraction

/-! Construction of a fixed two-valued equality tester from a nontrivial split
applicative algebra. The intermediate fixed-point detector is compiled by the
proved stratified bracket-abstraction algorithm, so no additional abstraction
or Boolean operation is assumed.
-/
@[expose] public section

namespace OpenTuring.Calculus.Applicative
open Splitting

/-- One represented function distinguishes fixed points using two fixed values. -/
structure BooleanTester {A : Type u} (app : A → A → A) where
  code : A
  truth : A
  falsity : A
  different : truth ≠ falsity
  yes : ∀ f x, app f x = x → app (app code f) x = truth
  no : ∀ f x, app f x ≠ x → app (app code f) x = falsity

namespace BooleanTester
variable {A : Type u} {s : Signature A}

private def detectorBody (s : Signature A) (W : A) : Stratified.Term A :=
  .app (.app (Stratified.constant W)
    (Stratified.lift s (.app (Stratified.var 0) (Stratified.var 1)))) (Stratified.var 1)

private def detector (s : Signature A) (W : A) : A :=
  Stratified.eval s (fun _ => s.tester)
    (Stratified.abstract s 0 (Stratified.abstract s 1 (detectorBody s W)))

private theorem detector_action (laws : PositiveLaws s Eq) (W f x : A) :
    s.app (s.app (detector s W) f) x = s.app (s.app W (K s (s.app f x))) x := by
  let types : Nat → Int := fun i => if i = 0 then 1 else 0
  have body : Stratified.Typed types (detectorBody s W) 0 := by
    refine ⟨⟨trivial,Stratified.lift_typed ?_⟩,?_⟩
    · exact ⟨rfl,rfl⟩
    · rfl
  have outer : Stratified.Typed types (Stratified.abstract s 1 (detectorBody s W)) (types 0) :=
    Stratified.abstract_typed 1 body
  change s.app (s.app (Stratified.eval s (fun _ => s.tester)
    (Stratified.abstract s 0 (Stratified.abstract s 1 (detectorBody s W)))) f) x = _
  rw [Stratified.abstraction_action laws 0 _ outer,
    Stratified.abstraction_action laws 1 _ body]
  change s.app (s.app W (Stratified.eval s _ (Stratified.lift s _))) x = _
  rw [Stratified.eval_lift laws]
  rfl

private def testerCode (s : Signature A) (W J : A) : A :=
  s.app (s.app (S s) (K s (s.app (S s) (K s (s.app W (K s J)))))) (detector s W)

private theorem testerCode_action (laws : PositiveLaws s Eq) (W J f x : A) :
    s.app (s.app (testerCode s W J) f) x =
      s.app (s.app W (K s J)) (s.app (s.app W (K s (s.app f x))) x) := by
  unfold testerCode
  rw [laws.b,laws.k,laws.b,laws.k,detector_action laws]

/-- The truth value used by the explicit split-algebra construction. -/
def splitTruth (s : Signature A) (a : A) : A := T s a a

/-- The false value uses the same finite discriminator term as the tester. -/
def splitFalsity (s : Signature A) (a b : A) : A :=
  s.app (s.app (Splitting.W s a b) (K s (splitTruth s a))) (splitTruth s a)

/-- The split algebra supplies a tester with these exact term-defined
Boolean values. The equalities let first-order interpretations use fixed
membership formulas without choosing their truth and false parameters. -/
theorem exists_of_split_with_values (laws : PositiveLaws s Eq) (split : Total s)
    (a b : A) (different : a ≠ b) :
    ∃tester : BooleanTester s.app,
      tester.truth = splitTruth s a ∧ tester.falsity = splitFalsity s a b ∧
        ∀x, s.app tester.truth x = x := by
  let W := Splitting.W s a b
  let J := T s a a
  have discriminator := Splitting.weak laws split a b different
  let q := testerCode s W J
  let bottom := s.app (s.app W (K s J)) J
  have distinct : J ≠ bottom := (discriminator.2 J).symm
  refine ⟨⟨q,J,bottom,distinct,?_,?_⟩,rfl,rfl,?_⟩
  · intro f x fixed
    change s.app (s.app (testerCode s W J) f) x = J
    rw [testerCode_action laws,fixed]
    exact discriminator.1 J _ (discriminator.2 x).symm
  · intro f x not_fixed
    change s.app (s.app (testerCode s W J) f) x = bottom
    rw [testerCode_action laws,discriminator.1 (s.app f x) x not_fixed]
  · intro x
    exact laws.diag a x

/-- Retain the identity calibration without exposing the selected values. -/
theorem exists_of_split_with_identity (laws : PositiveLaws s Eq) (split : Total s)
    (a b : A) (different : a ≠ b) :
    ∃tester : BooleanTester s.app, ∀x, s.app tester.truth x = x := by
  obtain ⟨tester,_,_,identity⟩ := exists_of_split_with_values laws split a b different
  exact ⟨tester,identity⟩

/-- Discarding the additional identity calibration gives the general tester. -/
theorem exists_of_split (laws : PositiveLaws s Eq) (split : Total s)
    (a b : A) (different : a ≠ b) : Nonempty (BooleanTester s.app) := by
  obtain ⟨tester,_⟩ := exists_of_split_with_identity laws split a b different
  exact ⟨tester⟩

/-- The represented equality tester has exactly the intended two cases. -/
theorem equal_case (tester : BooleanTester s.app) (laws : PositiveLaws s Eq) (x : A) :
    s.app (s.app tester.code (K s x)) x = tester.truth :=
  tester.yes _ _ (laws.k _ _)

theorem unequal_case (tester : BooleanTester s.app) (laws : PositiveLaws s Eq)
    {x y : A} (different : x ≠ y) :
    s.app (s.app tester.code (K s x)) y = tester.falsity :=
  tester.no _ _ (by rw [laws.k]; exact different)

theorem equality_iff (tester : BooleanTester s.app) (laws : PositiveLaws s Eq) (x y : A) :
    s.app (s.app tester.code (K s x)) y = tester.truth ↔ x = y := by
  constructor
  · intro h
    classical
    by_cases same : x = y
    · exact same
    · exact False.elim (tester.different ((unequal_case tester laws same).symm.trans h).symm)
  · rintro rfl
    exact equal_case tester laws x

end BooleanTester
end OpenTuring.Calculus.Applicative
