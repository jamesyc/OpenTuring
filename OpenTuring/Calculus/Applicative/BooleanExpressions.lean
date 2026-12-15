module
public import OpenTuring.Calculus.Applicative.TypedExpressions
public import OpenTuring.Calculus.Applicative.BooleanTester

/-! Typed Boolean expressions and a represented pairing of values.
The constructions compile through S/K abstraction. The pairing is used only
to combine truth values; it is not identified with a set-theoretic ordered pair.
-/
@[expose] public section

namespace OpenTuring.Calculus.Applicative.Stratified.Expression
open Splitting
open OpenTuring.Logic.Membership (pushValue)
variable {A : Type u} {s : Signature A} {types : Nat → Int} {level : Int}

def equality (tester : BooleanTester s.app) (x y : Expression s types level) : Expression s types level :=
  ((constant ((level+1)+1) tester.code).app x.lift).app y

@[simp] theorem eval_equality (laws : PositiveLaws s Eq) (tester : BooleanTester s.app)
    (env : Nat → A) (x y : Expression s types level) :
    (equality tester x y).eval env = s.app (s.app tester.code (K s (x.eval env))) (y.eval env) := by
  simp only [equality,eval_app,eval_constant,eval_lift laws]

theorem equality_truth_iff (laws : PositiveLaws s Eq) (tester : BooleanTester s.app)
    (env : Nat → A) (x y : Expression s types level) :
    (equality tester x y).eval env = tester.truth ↔ x.eval env = y.eval env := by
  rw [eval_equality laws]
  exact tester.equality_iff laws _ _

theorem equality_boolean (laws : PositiveLaws s Eq) (tester : BooleanTester s.app)
    (env : Nat → A) (x y : Expression s types level) :
    (equality tester x y).eval env = tester.truth ∨ (equality tester x y).eval env = tester.falsity := by
  classical
  by_cases same : x.eval env = y.eval env
  · exact .inl ((equality_truth_iff laws tester env x y).mpr same)
  · exact .inr (by rw [eval_equality laws]; exact tester.unequal_case laws same)

/-- Three typed abstractions package two values of the same level. -/
def churchPair (p q : Expression s types level) : Expression s types (level+3) :=
  let p' := ((p.weaken (level+2)).weaken (level+1)).weaken level
  let q' := ((q.weaken (level+2)).weaken (level+1)).weaken level
  let z := varAt (s := s)
    (types := pushValue (pushValue (pushValue types (level+2)) (level+1)) level)
    2 ((level+1)+1) (by change level+2 = (level+1)+1; omega)
  let body := (z.app p'.lift).app q'
  (((body.lambda.lambda).cast (by omega : (level+1)+1 = level+2)).lambda).cast (by omega)

theorem churchPair_action (laws : PositiveLaws s Eq) (env : Nat → A)
    (p q : Expression s types level) (z u v : A) :
    s.app (s.app (s.app ((churchPair p q).eval env) z) u) v =
      s.app (s.app z (K s (p.eval env))) (q.eval env) := by
  simp only [churchPair,eval_cast,eval_lambda laws,eval_app,eval_lift laws,eval_weaken,eval_varAt,pushValue]

/-- The compiled package is injective in its two semantic values. -/
theorem churchPair_eq_iff (laws : PositiveLaws s Eq) (env : Nat → A)
    (p q p' q' : Expression s types level) :
    (churchPair p q).eval env = (churchPair p' q').eval env ↔
      p.eval env = p'.eval env ∧ q.eval env = q'.eval env := by
  constructor
  · intro same
    have first := congrArg (fun code => s.app (s.app (s.app code (I s)) s.tester) s.tester) same
    have second := congrArg (fun code => s.app (s.app (s.app code (K s (I s))) s.tester) s.tester) same
    rw [churchPair_action laws,churchPair_action laws,identity_law laws,identity_law laws,
      laws.k,laws.k] at first
    rw [churchPair_action laws,churchPair_action laws,laws.k,laws.k,
      identity_law laws,identity_law laws] at second
    exact ⟨first,second⟩
  · rintro ⟨first,second⟩
    apply Splitting.extensional laws
    intro z
    apply Splitting.extensional laws
    intro u
    apply Splitting.extensional laws
    intro v
    rw [churchPair_action laws,churchPair_action laws,first,second]

end OpenTuring.Calculus.Applicative.Stratified.Expression
