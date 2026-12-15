module
public import OpenTuring.Calculus.Applicative.Representability

/-! Membership carried by represented Boolean-valued functions.

Objects are arbitrary elements of an extensional applicative algebra. A set is
an object whose application always returns one of the two fixed truth values;
its members are exactly the arguments returning truth. Extensionality is
therefore asserted for sets. Objects outside this predicate are not silently
identified with the empty set.
-/
@[expose] public section

namespace OpenTuring.SetTheory.Applicative
open OpenTuring.Calculus.Applicative
open OpenTuring.Calculus.Applicative.Splitting
open OpenTuring.Calculus.Applicative.Stratified
open OpenTuring.Logic.Membership (pushValue)

namespace BooleanMembership
variable {A : Type u} {s : Signature A}

/-- The explicit set predicate; arbitrary objects need not satisfy it. -/
def IsSet (ctx : Stratified.BooleanContext s) (f : A) : Prop :=
  ∀x, s.app f x = ctx.tester.truth ∨ s.app f x = ctx.tester.falsity

/-- Membership has a sethood guard on its right-hand argument. -/
def Membership (ctx : Stratified.BooleanContext s) (x f : A) : Prop :=
  IsSet ctx f ∧ s.app f x = ctx.tester.truth

theorem membership_set (ctx : Stratified.BooleanContext s) {x f : A}
    (member : Membership ctx x f) : IsSet ctx f := member.1

/-- Equality of extensions identifies exactly the represented sets. -/
theorem set_extensional (ctx : Stratified.BooleanContext s) {a b : A}
    (setA : IsSet ctx a) (setB : IsSet ctx b)
    (same : ∀x, Membership ctx x a ↔ Membership ctx x b) : a = b := by
  apply Splitting.extensional ctx.laws
  intro x
  rcases setA x with yesA | noA
  · have yesB := ((same x).mp ⟨setA,yesA⟩).2
    exact yesA.trans yesB.symm
  · rcases setB x with yesB | noB
    · have yesA := ((same x).mpr ⟨setB,yesB⟩).2
      exact False.elim (ctx.tester.different (yesA.symm.trans noA))
    · exact noA.trans noB.symm

theorem empty_set (ctx : Stratified.BooleanContext s) : IsSet ctx (K s ctx.tester.falsity) :=
  fun _ => .inr (ctx.laws.k _ _)

theorem empty_membership (ctx : Stratified.BooleanContext s) (x : A) :
    ¬Membership ctx x (K s ctx.tester.falsity) := by
  intro member
  have bad := (ctx.laws.k ctx.tester.falsity x).symm.trans member.2
  exact ctx.tester.different bad.symm

theorem universe_set (ctx : Stratified.BooleanContext s) : IsSet ctx (K s ctx.tester.truth) :=
  fun _ => .inl (ctx.laws.k _ _)

theorem universe_membership (ctx : Stratified.BooleanContext s) (x : A) :
    Membership ctx x (K s ctx.tester.truth) :=
  ⟨universe_set ctx,ctx.laws.k _ _⟩

/-- Sethood itself has a finite characteristic expression. The variable tested
as a function lies one type above the universally bound argument. -/
theorem set_representable (ctx : Stratified.BooleanContext s) {types : Nat → Int} {level : Int}
    (expr : Expression s types level) :
    ctx.Representable types (fun env => IsSet ctx (expr.eval env)) := by
  let t := level - 1
  let body : Expression s (pushValue types t) t :=
    ((expr.weaken t).cast (by dsimp [t]; omega)).app (Expression.varAt 0 t rfl)
  have yes : ctx.Representable (pushValue types t)
      (fun env => body.eval env = ctx.tester.truth) :=
    Stratified.BooleanContext.Representable.equality body (Expression.constant t ctx.tester.truth)
  have no : ctx.Representable (pushValue types t)
      (fun env => body.eval env = ctx.tester.falsity) :=
    Stratified.BooleanContext.Representable.equality body (Expression.constant t ctx.tester.falsity)
  apply (yes.or no).all.congr
  intro env
  change (∀x, body.eval (pushValue env x) = ctx.tester.truth ∨
    body.eval (pushValue env x) = ctx.tester.falsity) ↔ _
  have action (x : A) : body.eval (pushValue env x) = s.app (expr.eval env) x := by
    simp only [body,Expression.eval_app,Expression.eval_cast,Expression.eval_weaken]
    rfl
  simp only [action,IsSet]

/-- Membership of arbitrary typed applicative expressions is represented.
This supports finite formula substitution without adding application to the
membership language. -/
theorem expression_membership_representable (ctx : Stratified.BooleanContext s)
    {types : Nat → Int} {level : Int} (item : Expression s types level)
    (object : Expression s types (level+1)) :
    ctx.Representable types (fun env => Membership ctx (item.eval env) (object.eval env)) := by
  have test : ctx.Representable types
      (fun env => (object.app item).eval env = ctx.tester.truth) :=
    Stratified.BooleanContext.Representable.equality (object.app item)
      (Expression.constant level ctx.tester.truth)
  exact ((set_representable ctx object).and test).congr (fun _ => Iff.rfl)

/-- A stratified membership atom is represented at every requested output level. -/
theorem membership_representable (ctx : Stratified.BooleanContext s) (types : Nat → Int)
    (i j : Nat) (compatible : types i + 1 = types j) :
    ctx.Representable types (fun env => Membership ctx (env i) (env j)) := by
  let object : Expression s types (types i + 1) := Expression.varAt j _ compatible.symm
  let item : Expression s types (types i) := Expression.var i
  have sethood := set_representable ctx object
  have test : ctx.Representable types
      (fun env => (object.app item).eval env = ctx.tester.truth) :=
    Stratified.BooleanContext.Representable.equality (object.app item)
      (Expression.constant (types i) ctx.tester.truth)
  exact (sethood.and test).congr (fun _ => Iff.rfl)

end BooleanMembership
end OpenTuring.SetTheory.Applicative
