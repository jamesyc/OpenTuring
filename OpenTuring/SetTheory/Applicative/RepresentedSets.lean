module
public import OpenTuring.SetTheory.Applicative.BooleanMembership

/-! Turn finite characteristic expressions into actual represented sets, with
parameter dependence retained. The output expression has exactly one type
level above the membership argument. The family theorem identifies its value
with a known set only through guarded set extensionality.
-/
@[expose] public section

namespace OpenTuring.SetTheory.Applicative.BooleanMembership
open OpenTuring.Calculus.Applicative
open OpenTuring.Calculus.Applicative.Splitting
open OpenTuring.Calculus.Applicative.Stratified
open OpenTuring.Logic.Membership (pushValue)

variable {A : Type u} {s : Signature A} (ctx : BooleanContext s)

/-- Parameterized comprehension for any predicate with a proved finite
characteristic expression. The statement itself asserts actual set existence. -/
theorem representable_sets {types : Nat → Int} {level : Int} {P : (Nat → A) → Prop}
    (represented : ctx.Representable (pushValue types level) P) :
    ∃ expr : Expression s types (level+1),
      (∀env, IsSet ctx (expr.eval env)) ∧
      ∀env x, Membership ctx x (expr.eval env) ↔ P (pushValue env x) := by
  obtain ⟨body,correct⟩ := represented level
  have sethood (env : Nat → A) : IsSet ctx (body.lambda.eval env) := by
    intro x
    rw [Expression.eval_lambda ctx.laws]
    exact correct.boolean _
  refine ⟨body.lambda,sethood,?_⟩
  intro env x
  constructor
  · intro member
    have value := member.2
    rw [Expression.eval_lambda ctx.laws] at value
    exact (correct.truth _).mp value
  · intro property
    refine ⟨sethood env,?_⟩
    rw [Expression.eval_lambda ctx.laws]
    exact (correct.truth _).mpr property

/-- An explicitly represented membership predicate represents the corresponding
family of sets, even when that family is type raising or type lowering in its
parameters. No graph of the external semantic family is assumed. -/
theorem representable_set_family {types : Nat → Int} {level : Int}
    (family : (Nat → A) → A) (sethood : ∀env, IsSet ctx (family env))
    (represented : ctx.Representable (pushValue types level)
      (fun env => Membership ctx (env 0) (family (fun i => env (i+1))))) :
    ∃ expr : Expression s types (level+1), ∀env, expr.eval env = family env := by
  obtain ⟨expr,sets,correct⟩ := representable_sets ctx represented
  refine ⟨expr,?_⟩
  intro env
  apply set_extensional ctx (sets env) (sethood env)
  intro x
  exact correct env x

end OpenTuring.SetTheory.Applicative.BooleanMembership
