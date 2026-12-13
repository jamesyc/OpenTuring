module
public import OpenTuring.Logic.ExpandedTemplates
public import OpenTuring.Logic.NamedParameters

open OpenTuring.Logic.Membership
@[expose] public section

open OpenTuring

namespace OpenTuring.Logic.FirstOrder.Expanded

universe u v w
variable {X : Type u} {Y : Type v} {V : Type w}

def Argument.mapNames (f : X → Y) : Argument X → Argument Y
  | .variable i => .variable i
  | .named x => .named (f x)

def Formula.mapNames (f : X → Y) : Formula X → Formula Y
  | .bot => .bot
  | .eq a b => .eq (a.mapNames f) (b.mapNames f)
  | .mem a b => .mem (a.mapNames f) (b.mapNames f)
  | .order a b => .order (a.mapNames f) (b.mapNames f)
  | .and p q => .and (p.mapNames f) (q.mapNames f)
  | .or p q => .or (p.mapNames f) (q.mapNames f)
  | .imp p q => .imp (p.mapNames f) (q.mapNames f)
  | .all p => .all (p.mapNames f)
  | .ex p => .ex (p.mapNames f)

theorem Argument.mapNames_rename (a : Argument X) (f : X → Y) (σ : Nat → Nat) :
    (a.rename σ).mapNames f = (a.mapNames f).rename σ := by cases a <;> rfl

theorem Argument.mapNames_bound (a : Argument X) (f : X → Y) (n : Nat) :
    (a.mapNames f).bound n ↔ a.bound n := by cases a <;> rfl

theorem mapNames_bound (p : Formula X) (f : X → Y) (n : Nat) :
    Bound (p.mapNames f) n ↔ Bound p n := by
  induction p generalizing n <;> simp only [Formula.mapNames, Bound,Argument.mapNames_bound, *]

theorem Argument.mapNames_names (a : Argument X) (f : X → Y) :
    (a.mapNames f).names = a.names.map f := by cases a <;> rfl

theorem mapNames_names (p : Formula X) (f : X → Y) :
    (p.mapNames f).names = p.names.map f := by
  induction p <;> simp only [Formula.names,Formula.mapNames,Argument.mapNames_names,List.map_append,List.map_nil , *]

theorem Argument.mapNames_lower (a : Argument X) (f : X → Y) (slot : Y → Nat) (n : Nat) :
    (a.mapNames f).lower slot n = a.lower (slot ∘ f) n := by cases a <;> rfl

theorem mapNames_lower (p : Formula X) (f : X → Y) (slot : Y → Nat) (n : Nat) :
    (p.mapNames f).lower slot n = p.lower (slot ∘ f) n := by
  induction p generalizing n <;> simp only [Formula.mapNames,Formula.lower,Argument.mapNames_lower , *]

theorem Argument.mapNames_substitute (a : Argument X) (f : X → Y) (args : Nat → Argument X) :
    (a.substitute args).mapNames f = (a.mapNames f).substitute (fun i => (args i).mapNames f) := by
  cases a <;> rfl

theorem mapNames_substitute (p : Formula X) (f : X → Y) (args : Nat → Argument X) :
    (p.substitute args).mapNames f = (p.mapNames f).substitute (fun i => (args i).mapNames f) := by
  have liftMap (args : Nat → Argument X) :
      (fun i => (liftNames args i).mapNames f) =
        liftNames (fun i => (args i).mapNames f) := by
    funext i
    cases i with
    | zero => rfl
    | succ i => exact Argument.mapNames_rename _ _ _
  induction p generalizing args <;>
    simp only [Formula.mapNames,Formula.substitute,Argument.mapNames_substitute, *]

theorem mapNames_membership (p : OpenTuring.Logic.Membership.Formula) (f : X → Y) :
    (Formula.membership p).mapNames f = Formula.membership p := by
  induction p <;> simp only [Formula.membership,Formula.mapNames,Argument.mapNames , *]

theorem mapNames_template {n : Nat} (p : ScopedFormula n)
    (args : Fin n → Argument X) (f : X → Y) :
    (instantiateTemplate p args).mapNames f = instantiateTemplate p (fun i => (args i).mapNames f) := by
  simp only [instantiateTemplate, mapNames_substitute, mapNames_membership]
  congr 1
  funext i
  split <;> rfl

/-- Interpreting renamed parameters is composition of their valuations. -/
theorem Argument.mapNames_value (a : Argument X) (f : X → Y) (names : Y → V) (env : Nat → V) :
    (a.mapNames f).value names env = a.value (names ∘ f) env := by
  cases a <;> rfl

theorem mapNames_eval (E G : V → V → Prop) (p : Formula X) (f : X → Y)
    (names : Y → V) (env : Nat → V) :
    eval E G names (p.mapNames f) env ↔ eval E G (names ∘ f) p env := by
  induction p generalizing env <;>
    simp only [Formula.mapNames, eval, Argument.mapNames_value, *]

end OpenTuring.Logic.FirstOrder.Expanded
