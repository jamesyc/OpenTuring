module
public import OpenTuring.Calculus.Applicative.StratifiedAbstraction
public import OpenTuring.Logic.Membership.Renaming

/-! Typed expressions compiled to the finite S/K normal-term language.
Weakening and lambda binding reuse the library's de Bruijn assignment operation.
All constructors carry a checked relative integer stratification and expose
proved semantic equations.
-/
@[expose] public section

namespace OpenTuring.Calculus.Applicative.Stratified
open Splitting
open OpenTuring.Logic.Membership (pushValue)

namespace Term
variable {A : Type u}

def rename (σ : Nat → Nat) : Term A → Term A
  | .leaf n (.var i) => .leaf n (.var (σ i))
  | .leaf n (.constant x) => .leaf n (.constant x)
  | .app f x => .app (rename σ f) (rename σ x)

def Occurs (i : Nat) : Term A → Prop
  | .leaf _ (.var j) => i = j
  | .leaf _ (.constant _) => False
  | .app f x => Occurs i f ∨ Occurs i x

theorem eval_rename (s : Signature A) (env : Nat → A) (σ : Nat → Nat) (term : Term A) :
    eval s env (rename σ term) = eval s (env ∘ σ) term := by
  induction term with
  | leaf n atom => cases atom <;> rfl
  | app f x hf hx =>
    change s.app (eval s env (rename σ f)) (eval s env (rename σ x)) = _
    rw [hf,hx]
    rfl

theorem rename_typed {types target : Nat → Int} {level : Int} {term : Term A}
    (typed : Typed types term level) (σ : Nat → Nat)
    (agrees : ∀ i, Occurs i term → target (σ i) = types i) :
    Typed target (rename σ term) level := by
  induction term generalizing level with
  | leaf n atom =>
    cases atom with
    | var i => simpa only [rename,Typed,agrees i rfl] using typed
    | constant x => trivial
  | app f x hf hx => exact ⟨hf typed.1 (fun i h => agrees i (.inl h)),
      hx typed.2 (fun i h => agrees i (.inr h))⟩

theorem not_occurs_abstract (s : Signature A) (index : Nat) (term : Term A) :
    ¬Occurs index (abstract s index term) := by
  induction term with
  | leaf n atom =>
    cases atom with
    | var i =>
      by_cases same : i = index
      · simp only [abstract,same,ite_true,constant,Occurs,not_false_eq_true]
      · simp only [abstract,same,ite_false,Occurs]
        exact Ne.symm same
    | constant x => exact id
  | app f x hf hx =>
    change ¬((False ∨ _) ∨ _)
    exact fun h => h.elim (fun h => h.elim id hf) hx

end Term

structure Expression {A : Type u} (s : Signature A) (types : Nat → Int) (level : Int) where
  term : Term A
  typed : Typed types term level

namespace Expression
variable {A : Type u} {s : Signature A} {types : Nat → Int} {level : Int}

def eval (expr : Expression s types level) (env : Nat → A) : A := Stratified.eval s env expr.term

def var (i : Nat) : Expression s types (types i) := ⟨Stratified.var i,by simp [Stratified.var,Typed]⟩
def varAt (i : Nat) (level : Int) (same : types i = level) : Expression s types level :=
  ⟨Stratified.var i,by simpa only [Stratified.var,Typed,Int.natCast_zero,Int.add_zero] using same⟩
def constant (level : Int) (x : A) : Expression s types level := ⟨Stratified.constant x,trivial⟩
def app (f : Expression s types (level+1)) (x : Expression s types level) : Expression s types level :=
  ⟨.app f.term x.term,⟨f.typed,x.typed⟩⟩
def lift (expr : Expression s types level) : Expression s types (level+1) :=
  ⟨Stratified.lift s expr.term,lift_typed expr.typed⟩
def cast (expr : Expression s types level) {target : Int} (same : level = target) : Expression s types target :=
  same ▸ expr

def weaken (new : Int) (expr : Expression s types level) : Expression s (pushValue types new) level :=
  ⟨Term.rename Nat.succ expr.term,expr.typed |> fun h => Term.rename_typed h _ (fun _ _ => rfl)⟩

def lambda (body : Expression s (pushValue types level) level) : Expression s types (level+1) where
  term := Term.rename Nat.pred (abstract s 0 body.term)
  typed := Term.rename_typed (abstract_typed 0 body.typed) Nat.pred (by
    intro i occurs
    cases i with
    | zero => exact False.elim (Term.not_occurs_abstract s 0 body.term occurs)
    | succ i => rfl)

@[simp] theorem eval_var (env : Nat → A) (i : Nat) : (var (s := s) (types := types) i).eval env = env i := rfl
@[simp] theorem eval_varAt (env : Nat → A) (i : Nat) (same : types i = level) :
    (varAt (s := s) i level same).eval env = env i := rfl
@[simp] theorem eval_constant (env : Nat → A) (x : A) : (constant (s := s) (types := types) level x).eval env = x := rfl
@[simp] theorem eval_app (env : Nat → A) (f : Expression s types (level+1)) (x : Expression s types level) :
    (f.app x).eval env = s.app (f.eval env) (x.eval env) := rfl
@[simp] theorem eval_lift (laws : PositiveLaws s Eq) (env : Nat → A) (expr : Expression s types level) :
    expr.lift.eval env = K s (expr.eval env) := Stratified.eval_lift laws env expr.term
@[simp] theorem eval_cast (env : Nat → A) (expr : Expression s types level) {target : Int} (same : level = target) :
    (expr.cast same).eval env = expr.eval env := by cases same; rfl
@[simp] theorem eval_weaken (env : Nat → A) (x : A) (new : Int) (expr : Expression s types level) :
    (expr.weaken new).eval (pushValue env x) = expr.eval env := by
  unfold eval weaken
  rw [Term.eval_rename]
  rfl

/-- The lambda constructor is a finite compiled expression with the indicated
binding behavior, including for parameters under any surrounding context. -/
theorem eval_lambda (laws : PositiveLaws s Eq) (env : Nat → A)
    (body : Expression s (pushValue types level) level) (x : A) :
    s.app (body.lambda.eval env) x = body.eval (pushValue env x) := by
  change s.app (Stratified.eval s env (Term.rename Nat.pred (abstract s 0 body.term))) x = _
  rw [Term.eval_rename]
  have action := abstraction_action laws 0 body.term body.typed (env ∘ Nat.pred) x
  have same : replace (env ∘ Nat.pred) 0 x = pushValue env x := by
    funext i
    cases i <;> simp [replace,pushValue]
  rw [same] at action
  exact action

end Expression
end OpenTuring.Calculus.Applicative.Stratified
