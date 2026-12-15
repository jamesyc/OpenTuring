module
public import OpenTuring.Theory.NFU.SingletonPermutation
public import OpenTuring.Theory.NFU.ExpressionSubstitution
public import OpenTuring.SetTheory.Applicative.RepresentedSets

/-! Actual represented readers and the range selector used by the CS argument.
The type-raising inverse map and type-lowering forward map come from the
internal singleton bijection. Their membership predicates are compiled by
finite S/K abstraction, with the exact parameter levels shown in the proof.
-/
@[expose] public section

namespace OpenTuring.Theory.NFU
open OpenTuring.Calculus.Applicative
open OpenTuring.Calculus.Applicative.Splitting
open OpenTuring.Calculus.Applicative.Stratified
open OpenTuring.SetTheory.Applicative.BooleanMembership
open OpenTuring.Logic.Membership (pushValue)

namespace SingletonPermutation
variable {A : Type u} {s : Signature A} [Nonempty A]
variable (ctx : BooleanContext s)
variable {model : SetModel (IsSet ctx) (Membership ctx)}
variable (perm : SingletonPermutation model)
variable (domain_sets : ∀x, Membership ctx x perm.domain → IsSet ctx x)
include domain_sets

/-- The inverse reader is represented with the type-correct preliminary
application to a fixed argument. -/
theorem backward_reader (q : A) :
    ∃U, ∀t, s.app U t = perm.backward (s.app t q) := by
  let outer : Nat → Int := fun _ => 0
  let types := pushValue outer 1
  let bodyTypes := pushValue types 0
  let input : Expression s bodyTypes 0 :=
    (Expression.varAt (s := s) (types := bodyTypes) 1 1 rfl).app (Expression.constant 0 q)
  let item : Expression s bodyTypes 0 := Expression.varAt 0 0 rfl
  have represented := ExpressionSubstitution.graph_member ctx perm.backward_defined input item
  have family : ctx.Representable (pushValue types 0)
      (fun env => Membership ctx (env 0) (perm.backward (s.app (env 1) q))) := by
    exact represented.congr (fun _ => Iff.rfl)
  obtain ⟨expr,correct⟩ := representable_set_family ctx (level := 0)
    (fun env => perm.backward (s.app (env 0) q))
    (fun env => domain_sets _ (perm.backward_mem _)) family
  refine ⟨expr.lambda.eval (fun _ => ctx.tester.truth),?_⟩
  intro t
  rw [Expression.eval_lambda ctx.laws,correct]
  rfl

/-- The forward reader adds one represented constant-function layer, giving
its required homogeneous input/output type. -/
theorem forward_reader : ∃V, ∀t, s.app V t = K s (perm.forward t) := by
  let outer : Nat → Int := fun _ => 0
  let types := pushValue outer 2
  let bodyTypes := pushValue types 0
  have defined : NF.Definable (Membership ctx) (Fin.cases 2 (fun _ : Fin 1 => 1))
      (fun args => perm.forward (args 0) = args 1) := by
    exact (perm.forward_defined.translate 1).retype _ (by
      intro i
      cases i using Fin.cases with
      | zero => rfl
      | succ i => rfl)
  let input : Expression s bodyTypes 2 := Expression.varAt 1 2 rfl
  let item : Expression s bodyTypes 0 := Expression.varAt 0 0 rfl
  have represented := ExpressionSubstitution.graph_member ctx defined input item
  have family : ctx.Representable (pushValue types 0)
      (fun env => Membership ctx (env 0) (perm.forward (env 1))) :=
    represented.congr (fun _ => Iff.rfl)
  obtain ⟨expr,correct⟩ := representable_set_family ctx (level := 0)
    (fun env => perm.forward (env 0)) (fun _ => domain_sets _ (perm.forward_mem _)) family
  refine ⟨expr.lift.lambda.eval (fun _ => ctx.tester.truth),?_⟩
  intro t
  rw [Expression.eval_lambda ctx.laws,Expression.eval_lift ctx.laws,correct]
  rfl

noncomputable def selectedValue (base q t : A) : A := by
  classical
  exact if Membership ctx t perm.domain then perm.forward (perm.forward t)
    else perm.backward (s.app (s.app (s.app (s.app base t) q) q) q)

omit domain_sets in
/-- The selected semantic value always belongs to the given internal domain. -/
theorem selectedValue_mem (base q t : A) : Membership ctx (perm.selectedValue ctx base q t) perm.domain := by
  classical
  by_cases member : Membership ctx t perm.domain <;>
    simp only [selectedValue,member,ite_true,ite_false]
  · exact perm.forward_mem _
  · exact perm.backward_mem _

/-- The actual range selector is compiled from the two represented readers.
Its values are double constant functions over the selected domain. -/
theorem selector_exists (base q : A) :
    ∃selector, ∀t, s.app selector t = K s (K s (perm.selectedValue ctx base q t)) := by
  classical
  obtain ⟨U,readU⟩ := perm.backward_reader ctx domain_sets q
  obtain ⟨V,readV⟩ := perm.forward_reader ctx domain_sets
  let outer : Nat → Int := fun _ => 0
  let types := pushValue (pushValue outer 3) 1
  let bodyTypes := pushValue types 0
  let t : Expression s bodyTypes 3 := Expression.varAt 2 3 rfl
  let c : Expression s bodyTypes 1 := Expression.varAt 1 1 rfl
  let z : Expression s bodyTypes 0 := Expression.varAt 0 0 rfl
  let left : Expression s bodyTypes 1 :=
    ((Expression.constant 3 V).app (((Expression.constant 4 V).app t).app
      (Expression.constant 2 q))).app c
  let right : Expression s bodyTypes 1 :=
    (Expression.constant 2 U).app ((((Expression.constant 4 base).app t).app
      (Expression.constant 2 q)).app (Expression.constant 1 q))
  have condition := expression_membership_representable ctx t (Expression.constant 4 perm.domain)
  have yes := expression_membership_representable ctx z left
  have no := expression_membership_representable ctx z right
  have leftValue (env : Nat → A) : left.eval env = perm.forward (perm.forward (env 2)) := by
    change s.app (s.app V (s.app (s.app V (env 2)) q)) (env 1) = _
    rw [readV,ctx.laws.k,readV,ctx.laws.k]
  have rightValue (env : Nat → A) : right.eval env =
      perm.backward (s.app (s.app (s.app (s.app base (env 2)) q) q) q) := by
    change s.app U (s.app (s.app (s.app base (env 2)) q) q) = _
    rw [readU]
  have predicate : ctx.Representable bodyTypes (fun env => Membership ctx (env 0)
      (perm.selectedValue ctx base q (env 2))) := by
    apply ((condition.and yes).or (condition.not.and no)).congr
    intro env
    change (Membership ctx (env 2) perm.domain ∧ Membership ctx (env 0) (left.eval env)) ∨
      (¬Membership ctx (env 2) perm.domain ∧ Membership ctx (env 0) (right.eval env)) ↔ _
    rw [leftValue,rightValue]
    by_cases member : Membership ctx (env 2) perm.domain <;> simp [selectedValue,member]
  obtain ⟨expr,correct⟩ := representable_set_family ctx (level := 0)
    (fun env => perm.selectedValue ctx base q (env 1))
    (fun env => domain_sets _ (perm.selectedValue_mem ctx base q _)) predicate
  let environment : Nat → A := fun _ => ctx.tester.truth
  refine ⟨expr.lambda.lift.lambda.eval environment,?_⟩
  intro value
  rw [Expression.eval_lambda ctx.laws,Expression.eval_lift ctx.laws]
  apply congrArg (K s)
  apply Splitting.extensional ctx.laws
  intro argument
  rw [Expression.eval_lambda ctx.laws,correct,ctx.laws.k]
  rfl

end SingletonPermutation
end OpenTuring.Theory.NFU
