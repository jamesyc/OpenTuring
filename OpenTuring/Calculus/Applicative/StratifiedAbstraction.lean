module
public import OpenTuring.Calculus.Applicative.Splitting

/-! A finite stratified bracket-abstraction algorithm for the S/K equations.
Normal terms are application trees whose variable leaves carry explicit K
iterations. Its correctness is a structural induction. Constants may be
assigned any level, as separate parameter occurrences in the typed language.
-/
@[expose] public section

namespace OpenTuring.Calculus.Applicative.Stratified
open Splitting

inductive Atom (A : Type u) where
  | var (index : Nat)
  | constant (value : A)

inductive Term (A : Type u) where
  | leaf (lifts : Nat) (atom : Atom A)
  | app (fn arg : Term A)

def var {A : Type u} (i : Nat) : Term A := .leaf 0 (.var i)
def constant {A : Type u} (x : A) : Term A := .leaf 0 (.constant x)

def iterateK {A : Type u} (s : Signature A) : Nat → A → A
  | 0, x => x
  | n+1, x => K s (iterateK s n x)

def atomValue {A : Type u} (env : Nat → A) : Atom A → A
  | .var i => env i
  | .constant x => x

def eval {A : Type u} (s : Signature A) (env : Nat → A) : Term A → A
  | .leaf n atom => iterateK s n (atomValue env atom)
  | .app f x => s.app (eval s env f) (eval s env x)

/-- In a homogeneous application the function has one greater level. -/
def Typed {A : Type u} (types : Nat → Int) : Term A → Int → Prop
  | .leaf n (.var i), level => types i + (n : Int) = level
  | .leaf _ (.constant _), _ => True
  | .app f x, level => Typed types f (level+1) ∧ Typed types x level

/-- Every occurrence of the abstracted variable has its required K exponent. -/
def Compatible {A : Type u} (index : Nat) : Nat → Term A → Prop
  | depth, .leaf n (.var i) => i = index → n = depth
  | _, .leaf _ (.constant _) => True
  | depth, .app f x => Compatible index (depth+1) f ∧ Compatible index depth x

variable {A : Type u} (s : Signature A)

def lift : Term A → Term A
  | .leaf n atom => .leaf (n+1) atom
  | .app f x => .app (.app (constant (S s)) (lift f)) (lift x)

def abstract (index : Nat) : Term A → Term A
  | .leaf n (.var i) => if i = index then constant (I s) else .leaf (n+1) (.var i)
  | .leaf n (.constant x) => .leaf (n+1) (.constant x)
  | .app f x => .app (.app (constant (S s)) (abstract index f)) (abstract index x)

variable {s}

theorem identity_law (laws : PositiveLaws s Eq) (x : A) : s.app (I s) x = x := by
  unfold I
  rw [laws.b,laws.b,laws.b,laws.k,laws.k]

theorem eval_lift (laws : PositiveLaws s Eq) (env : Nat → A) (term : Term A) :
    eval s env (lift s term) = K s (eval s env term) := by
  induction term with
  | leaf n atom => rfl
  | app f x hf hx =>
    change s.app (s.app (S s) (eval s env (lift s f))) (eval s env (lift s x)) = _
    rw [hf,hx]
    exact liftK laws _ _


theorem lift_typed {types : Nat → Int} {term : Term A} {level : Int}
    (typed : Typed types term level) : Typed types (lift s term) (level+1) := by
  induction term generalizing level with
  | leaf n atom =>
    cases atom with
    | var i => dsimp [Typed,lift] at typed ⊢; omega
    | constant x => trivial
  | app f x hf hx => exact ⟨⟨trivial,hf typed.1⟩,hx typed.2⟩

theorem compatible_of_typed {types : Nat → Int} {term : Term A} {index depth : Nat}
    (typed : Typed types term (types index + (depth : Int))) : Compatible index depth term := by
  induction term generalizing depth with
  | leaf n atom =>
    cases atom with
    | var i =>
      intro same
      subst i
      dsimp [Typed] at typed
      omega
    | constant x => trivial
  | app f x hf hx =>
    exact ⟨hf (by simpa [Int.natCast_add,Int.add_assoc] using typed.1),hx typed.2⟩

theorem abstract_typed {types : Nat → Int} {term : Term A} {level : Int} (index : Nat)
    (typed : Typed types term level) : Typed types (abstract s index term) (level+1) := by
  induction term generalizing level with
  | leaf n atom =>
    cases atom with
    | var i =>
      by_cases same : i = index
      · simp only [abstract,same,ite_true,constant,Typed]
      · simp only [abstract,same,ite_false,Typed] at typed ⊢
        omega
    | constant x => trivial
  | app f x hf hx => exact ⟨⟨trivial,hf typed.1⟩,hx typed.2⟩

theorem eval_abstract (laws : PositiveLaws s Eq) (env : Nat → A)
    {term : Term A} {index depth : Nat} (compatible : Compatible index depth term) :
    s.app (eval s env (abstract s index term)) (iterateK s depth (env index)) = eval s env term := by
  induction term generalizing depth with
  | leaf n atom =>
    cases atom with
    | var i =>
      by_cases same : i = index
      · have exponent : n = depth := compatible same
        subst i
        subst n
        simp only [abstract,ite_true,eval,constant,atomValue,iterateK]
        exact identity_law laws _
      · simp only [abstract,same,ite_false,eval,atomValue,iterateK]
        exact laws.k _ _
    | constant x =>
      change s.app (K s _) _ = _
      exact laws.k _ _
  | app f x hf hx =>
    change s.app (s.app (s.app (S s) (eval s env (abstract s index f)))
      (eval s env (abstract s index x))) _ = _
    rw [laws.b]
    have first := hf compatible.1
    have second := hx compatible.2
    change s.app (eval s env (abstract s index f))
      (K s (iterateK s depth (env index))) = eval s env f at first
    rw [first,second]
    rfl

/-- The abstracted expression no longer depends on the selected variable. -/
theorem abstract_independent (index : Nat) (term : Term A) (env other : Nat → A)
    (agree : ∀ i, i ≠ index → env i = other i) :
    eval s env (abstract s index term) = eval s other (abstract s index term) := by
  induction term with
  | leaf n atom =>
    cases atom with
    | var i =>
      by_cases same : i = index
      · simp only [abstract,same,ite_true,constant,eval,atomValue,iterateK]
      · simp only [abstract,same,ite_false,eval,atomValue,agree i same]
    | constant x => rfl
  | app f x hf hx =>
    change s.app (s.app (S s) _) _ = s.app (s.app (S s) _) _
    rw [hf,hx]

def replace (env : Nat → A) (index : Nat) (value : A) : Nat → A :=
  fun i => if i = index then value else env i

/-- A typed finite term at the variable's level has the exact lambda action.
The generated representative is given explicitly by `abstract`, not assumed. -/
theorem abstraction_action (laws : PositiveLaws s Eq) {types : Nat → Int}
    (index : Nat) (term : Term A) (typed : Typed types term (types index))
    (env : Nat → A) (x : A) :
    s.app (eval s env (abstract s index term)) x = eval s (replace env index x) term := by
  have compatible : Compatible index 0 term :=
    compatible_of_typed (by simpa only [Int.natCast_zero,Int.add_zero] using typed)
  have independent := abstract_independent (s := s) index term env (replace env index x)
    (fun i ne => by simp only [replace,ite_eq_right ne])
  have action := eval_abstract laws (replace env index x) compatible
  simpa only [iterateK,replace,ite_true,←independent] using action

end OpenTuring.Calculus.Applicative.Stratified
