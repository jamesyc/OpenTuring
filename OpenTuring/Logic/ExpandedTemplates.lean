module
public import OpenTuring.Logic.ExpandedSubstitution
public import OpenTuring.Logic.Membership.ScopedFormula

open OpenTuring.Logic.Membership
@[expose] public section

namespace OpenTuring.Logic.FirstOrder.Expanded

universe u v
variable {Name : Type u} {V : Type v} {E G : V → V → Prop}

/-- Include a formula of the membership language in the named language. -/
def Formula.membership : OpenTuring.Logic.Membership.Formula → Formula Name
  | .bot => .bot
  | .mem i j => .mem (.variable i) (.variable j)
  | .eq i j => .eq (.variable i) (.variable j)
  | .and a b => .and (membership a) (membership b)
  | .or a b => .or (membership a) (membership b)
  | .imp a b => .imp (membership a) (membership b)
  | .all a => .all (membership a)
  | .ex a => .ex (membership a)

theorem membership_scope (p : OpenTuring.Logic.Membership.Formula) {n : Nat} (h : OpenTuring.Logic.Membership.Bound p n) :
    Bound (Formula.membership (Name := Name) p) n := by
  induction p generalizing n with
  | bot => trivial
  | mem | eq => exact h
  | and p q ip iq | or p q ip iq | imp p q ip iq => exact ⟨ip h.1,iq h.2⟩
  | all p ih | ex p ih => exact ih h

theorem membership_eval (names : Name → V) (p : OpenTuring.Logic.Membership.Formula) (s : Nat → V) :
    eval E G names (Formula.membership p) s ↔ OpenTuring.Logic.Membership.eval E p s := by
  induction p generalizing s <;> simp only [Formula.membership,eval,OpenTuring.Logic.Membership.eval,Argument.value, *]

/-- Instantiate a membership template with a complete, finite argument list.
Arguments are indexed by binder level, so their reversed indices give de Bruijn
slots. This raw operation does not bound replacement variables; use
`applyTemplate` for a result whose target scope is enforced by its type. -/
def instantiateTemplate {arity : Nat} (body : ScopedFormula arity)
    (args : Fin arity → Argument Name) : Formula Name :=
  (Formula.membership body.formula).substitute
    (fun i => if h : i < arity then args (Fin.rev ⟨i, h⟩) else .variable i)

theorem instantiateTemplate_scope {arity n : Nat} (body : ScopedFormula arity)
    (args : Fin arity → Argument Name) (bounded : ∀ i, (args i).bound n) :
    Bound (instantiateTemplate body args) n := by
  apply substitute_bound _ (membership_scope _ body.bound)
  intro i hi
  simpa only [dite_eq_left hi] using bounded (Fin.rev ⟨i, hi⟩)

theorem instantiateTemplate_eval {arity : Nat} (body : ScopedFormula arity)
    (args : Fin arity → Argument Name) (names : Name → V) (env : Nat → V) :
    eval E G names (instantiateTemplate body args) env ↔
      body.eval E (fun i => (args i.rev).value names env) := by
  rw [instantiateTemplate, eval_substitute, membership_eval]
  symm
  apply body.eval_iff_eval
  intro i
  simp only [dite_eq_left i.isLt]

/-- An expanded-language argument whose variable index is in the target scope.
Names do not consume variable slots. -/
inductive ScopedArgument (Name : Type u) (scope : Nat) where
  | variable (index : Fin scope)
  | named (name : Name)

namespace ScopedArgument

def toArgument : ScopedArgument Name n → Argument Name
  | .variable i => .variable i.val
  | .named name => .named name

theorem bound (a : ScopedArgument Name n) : a.toArgument.bound n := by
  cases a with
  | «variable» i => exact i.isLt
  | named _ => trivial

/-- Move an argument under a fresh innermost binder. -/
def shift : ScopedArgument Name n → ScopedArgument Name (n + 1)
  | .variable i => .variable i.succ
  | .named name => .named name

@[simp] theorem toArgument_shift (a : ScopedArgument Name n) :
    a.shift.toArgument = a.toArgument.rename Nat.succ := by cases a <;> rfl

end ScopedArgument

/-- An expanded formula together with its target-scope invariant. -/
structure ScopedExpression (Name : Type u) (scope : Nat) where
  formula : Formula Name
  bound : Bound formula scope

/-- Instantiate a membership template with scope-checked replacement arguments.
The template arity and the result's free-variable scope are independent. -/
def applyTemplate {arity scope : Nat} (body : ScopedFormula arity)
    (args : Fin arity → ScopedArgument Name scope) : ScopedExpression Name scope :=
  ⟨instantiateTemplate body (fun i => (args i).toArgument),
    instantiateTemplate_scope body _ (fun i => (args i).bound)⟩

theorem applyTemplate_eval {arity scope : Nat} (body : ScopedFormula arity)
    (args : Fin arity → ScopedArgument Name scope) (names : Name → V) (env : Nat → V) :
    eval E G names (applyTemplate body args).formula env ↔
      body.eval E (fun i => (args i.rev).toArgument.value names env) :=
  instantiateTemplate_eval (E := E) (G := G) body (fun i => (args i).toArgument) names env

theorem Argument.bound_shift {a : Argument Name} {n : Nat} (h : a.bound n) :
    (a.rename Nat.succ).bound (n+1) :=
  arg_rename_bound h (fun _ h => Nat.succ_lt_succ h)

theorem Argument.value_shift (names : Name → V) (a : Argument Name) (env : Nat → V) (x : V) :
    (a.rename Nat.succ).value names (pushValue env x) = a.value names env := by
  cases a <;> rfl

end OpenTuring.Logic.FirstOrder.Expanded
