module
public import OpenTuring.Theory.NFU.ApplicativeComprehension
public import OpenTuring.Theory.NFU.Definability

/-! Substitute finite typed applicative expressions into stratified membership
formulas. Parameters are supplied as closed constant expressions at their own
relative levels. This composes the existing NF formula compiler with finite
S/K abstraction; no new comprehension scheme is assumed.
-/
@[expose] public section

namespace OpenTuring.Theory.NFU
open OpenTuring.Calculus.Applicative
open OpenTuring.Calculus.Applicative.Splitting
open OpenTuring.Calculus.Applicative.Stratified
open OpenTuring.SetTheory.Applicative.BooleanMembership
open OpenTuring.Logic.Membership (pushValue)

namespace ExpressionSubstitution
variable {A : Type u} {s : Signature A}
variable {source target : Nat → Int}

def under (values : ∀i, Expression s target (source i)) (t : Int) :
    ∀i, Expression s (pushValue target t) (pushValue source t i)
  | 0 => Expression.varAt 0 t rfl
  | i+1 => (values i).weaken t

theorem under_eval (values : ∀i, Expression s target (source i)) (t : Int)
    (env : Nat → A) (x : A) :
    (fun i => (under values t i).eval (pushValue env x)) =
      pushValue (fun i => (values i).eval env) x := by
  funext i
  cases i with
  | zero => rfl
  | succ i => exact Expression.eval_weaken env x t (values i)

/-- Formula substitution preserves the actual semantics and the chosen types. -/
theorem representable (ctx : BooleanContext s) (p : Formula)
    (typed : StratifiedAt source p) (values : ∀i, Expression s target (source i)) :
    ctx.Representable target
      (fun env => p.eval (IsSet ctx) (Membership ctx) (fun i => (values i).eval env)) := by
  induction p generalizing source target with
  | bot => exact BooleanContext.Representable.falsity
  | set i => exact set_representable ctx (values i)
  | eq i j =>
    exact (BooleanContext.Representable.equality (values i) ((values j).cast typed.symm)).congr
      (fun _ => by simp only [Expression.eval_cast,Formula.eval])
  | mem i j =>
    exact (expression_membership_representable ctx (values i) ((values j).cast typed.symm)).congr
      (fun _ => by simp only [Expression.eval_cast,Formula.eval])
  | and p q hp hq => exact (hp typed.1 values).and (hq typed.2 values)
  | or p q hp hq => exact (hp typed.1 values).or (hq typed.2 values)
  | imp p q hp hq => exact (hp typed.1 values).imp (hq typed.2 values)
  | all p ih =>
    obtain ⟨t,body⟩ := typed
    apply (ih body (under values t)).all.congr
    intro env
    exact forall_congr' (fun x => by rw [under_eval])
  | ex p ih =>
    obtain ⟨t,body⟩ := typed
    apply (ih body (under values t)).ex.congr
    intro env
    exact exists_congr (fun x => by rw [under_eval])

/-- A predicate carrying a concrete NF stratification witness can be used with
typed applicative arguments in the Boolean membership structure. -/
theorem of_definable (ctx : BooleanContext s) {n : Nat} {types : Fin n → Int}
    {P : (Fin n → A) → Prop} (defined : NF.Definable (Membership ctx) types P)
    (values : ∀i, Expression s target (types i)) :
    ctx.Representable target (fun env => P (fun i => (values i).eval env)) := by
  classical
  obtain ⟨p,parameters,levels,typed,correct⟩ := defined
  let source := NF.withParameters types levels
  let expanded : ∀i, Expression s target (source i) := fun i => by
    by_cases free : i < n
    · exact (values ⟨i,free⟩).cast (by simp [source,NF.withParameters,free])
    · exact Expression.constant (source i) (parameters (i-n))
  have meaning (env : Nat → A) :
      (fun i => (expanded i).eval env) =
        NF.withParameters (fun i => (values i).eval env) parameters := by
    funext i
    by_cases free : i < n
    · simp only [expanded,free,dite_true,Expression.eval_cast,NF.withParameters,dite_true]
    · simp only [expanded,free,dite_false,Expression.eval_constant,NF.withParameters,dite_false]
  have compiled := representable ctx (Formula.ofMembership p)
    ((Formula.stratifiedAt_ofMembership p source).mpr typed) expanded
  apply compiled.congr
  intro env
  rw [meaning]
  exact (Formula.eval_ofMembership (IsSet ctx) (Membership ctx) p _).trans
    (correct (fun i => (values i).eval env))

/-- Membership in the set produced by a typed graph-defined operation can
be tested on applicative input expressions. The graph relation is supplied
with its actual type difference, which can be positive or negative. -/
theorem graph_member (ctx : BooleanContext s) {inputLevel outputLevel : Int}
    {f : A → A}
    (defined : NF.Definable (Membership ctx)
      (Fin.cases inputLevel (fun _ : Fin 1 => outputLevel))
      (fun args => f (args 0) = args 1))
    (input : Expression s target inputLevel)
    (member : Expression s target (outputLevel-1)) :
    ctx.Representable target (fun env => Membership ctx (member.eval env) (f (input.eval env))) := by
  let output : Expression s (pushValue target outputLevel) outputLevel := Expression.varAt 0 _ rfl
  have graph := of_definable ctx defined
    (Fin.cases (input.weaken outputLevel) (fun _ : Fin 1 => output))
  have membership := expression_membership_representable ctx (member.weaken outputLevel)
    (output.cast (by omega))
  apply (graph.and membership).ex.congr
  intro env
  have inputValue (x : A) : (input.weaken outputLevel).eval (pushValue env x) = input.eval env :=
    Expression.eval_weaken env x outputLevel input
  have memberValue (x : A) : (member.weaken outputLevel).eval (pushValue env x) = member.eval env :=
    Expression.eval_weaken env x outputLevel member
  change (∃x, f ((input.weaken outputLevel).eval (pushValue env x)) = output.eval (pushValue env x) ∧
    Membership ctx ((member.weaken outputLevel).eval (pushValue env x))
      ((output.cast (by omega)).eval (pushValue env x))) ↔ _
  simp only [inputValue,memberValue,Expression.eval_cast]
  change (∃x, f (input.eval env) = x ∧ Membership ctx (member.eval env) x) ↔ _
  exact ⟨fun ⟨x,same,property⟩ => same.symm ▸ property,
    fun property => ⟨f (input.eval env),rfl,property⟩⟩

end ExpressionSubstitution
end OpenTuring.Theory.NFU
