module
public import OpenTuring.SetTheory.Applicative.BooleanMembership
public import OpenTuring.Theory.NFU.Semantics

/-! Construction of the core NFU model from a split extensional applicative
algebra. Every comprehension instance is obtained from a finite typed S/K
expression. This theorem does not assert Infinity or a Cantorian-set axiom.
-/
@[expose] public section

namespace OpenTuring.Theory.NFU
open OpenTuring.Calculus.Applicative
open OpenTuring.Calculus.Applicative.Splitting
open OpenTuring.Calculus.Applicative.Stratified
open OpenTuring.SetTheory.Applicative.BooleanMembership
open OpenTuring.Logic.Membership (pushValue)

variable {A : Type u} {s : Signature A}

/-- Structural compilation of every stratified formula, including sethood atoms. -/
theorem formula_representable (ctx : BooleanContext s) (p : Formula)
    {types : Nat → Int} (typed : StratifiedAt types p) :
    ctx.Representable types (fun env => p.eval (IsSet ctx) (Membership ctx) env) := by
  induction p generalizing types with
  | bot => exact BooleanContext.Representable.falsity
  | set i => exact set_representable ctx (Expression.var i)
  | mem i j => exact membership_representable ctx types i j typed
  | eq i j =>
    exact BooleanContext.Representable.equality (Expression.var i)
      (Expression.varAt j (types i) typed.symm)
  | and p q hp hq => exact (hp typed.1).and (hq typed.2)
  | or p q hp hq => exact (hp typed.1).or (hq typed.2)
  | imp p q hp hq => exact (hp typed.1).imp (hq typed.2)
  | all p ih =>
    obtain ⟨t,body⟩ := typed
    exact (ih body).all
  | ex p ih =>
    obtain ⟨t,body⟩ := typed
    exact (ih body).ex

/-- The characteristic expression is abstracted at the comprehension variable's
own type. Boolean range proves sethood of the resulting object. -/
theorem applicative_comprehension (ctx : BooleanContext s) (p : Formula)
    (stratified : Stratified p) (env : Nat → A) :
    ∃a, IsSet ctx a ∧ ∀x, Membership ctx x a ↔
      p.eval (IsSet ctx) (Membership ctx) (pushValue env x) := by
  obtain ⟨types,typed⟩ := stratified
  let tail : Nat → Int := fun i => types (i+1)
  have same : pushValue tail (types 0) = types := by
    funext i
    cases i <;> rfl
  have bodyTyped : StratifiedAt (pushValue tail (types 0)) p := by
    rw [same]
    exact typed
  obtain ⟨body,correct⟩ := formula_representable ctx p bodyTyped (types 0)
  let a := body.lambda.eval env
  have action (x : A) : s.app a x = body.eval (pushValue env x) :=
    Expression.eval_lambda ctx.laws env body x
  have setA : IsSet ctx a := by
    intro x
    rw [action]
    exact correct.boolean _
  refine ⟨a,setA,?_⟩
  intro x
  change (IsSet ctx a ∧ s.app a x = ctx.tester.truth) ↔ _
  rw [action]
  exact ⟨fun h => (correct.truth _).mp h.2,
    fun h => ⟨setA,(correct.truth _).mpr h⟩⟩

/-- All core NFU axioms hold in the explicitly constructed membership structure. -/
theorem applicative_model (ctx : BooleanContext s) :
    SetModel (IsSet ctx) (Membership ctx) where
  member_set := membership_set ctx
  extensional := set_extensional ctx
  comprehension := applicative_comprehension ctx

end OpenTuring.Theory.NFU
