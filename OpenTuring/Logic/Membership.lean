module
public import Std
public import OpenTuring.Logic.AxiomSet

/-! De Bruijn formulas and natural deduction for first-order membership structures. -/

@[expose] public section
namespace OpenTuring.Logic.Membership

/-- First-order set-language formulas with de Bruijn variable indices. -/
inductive Formula where
 | bot : Formula
 | mem : Nat → Nat → Formula
 | eq : Nat → Nat → Formula
 | and : Formula → Formula → Formula
 | or : Formula → Formula → Formula
 | imp : Formula → Formula → Formula
 | all : Formula → Formula
 | ex : Formula → Formula
 deriving DecidableEq, Repr

/-- Extend a renaming under a binder, keeping the new bound variable fixed. -/
def lift (σ : Nat → Nat) : Nat → Nat
 | 0 => 0
 | n+1 => σ n + 1

/-- Rename free indices, lifting the index map under quantifiers. -/
def rename (σ : Nat → Nat) : Formula → Formula
 | .bot => .bot
 | .mem i j => .mem (σ i) (σ j)
 | .eq i j => .eq (σ i) (σ j)
 | .and a b => .and (rename σ a) (rename σ b)
 | .or a b => .or (rename σ a) (rename σ b)
 | .imp a b => .imp (rename σ a) (rename σ b)
 | .all a => .all (rename (lift σ) a)
 | .ex a => .ex (rename (lift σ) a)


/-- Make room for one new variable by increasing every free index. -/
def shift (a:Formula) := rename Nat.succ a
/-- Replace variable zero by `t` and remove its old position from the index space. -/
def substMap (t:Nat) : Nat→Nat | 0=>t | n+1=>n
/-- Instantiate a binder’s body with variable `t`. -/
def subst (t:Nat) (a:Formula) := rename (substMap t) a

/-- Free indices below the bound. -/
def Bound : Formula → Nat → Prop
  | .bot, _ => True
  | .mem i j, n => i < n ∧ j < n
  | .eq i j, n => i < n ∧ j < n
  | .and p q, n => Bound p n ∧ Bound q n
  | .or p q, n => Bound p n ∧ Bound q n
  | .imp p q, n => Bound p n ∧ Bound q n
  | .all p, n => Bound p (n+1)
  | .ex p, n => Bound p (n+1)


universe u
/-- Interpretation of a de Bruijn assignment after pushing an eigenvariable. -/
def pushValue {α : Type u} (s : Nat → α) (x : α) : Nat → α
  | 0 => x
  | n + 1 => s n

/-- Truth of the formula in a membership structure under a variable assignment. -/
def eval {α : Type u} (mem : α → α → Prop) : Formula → (Nat → α) → Prop
  | .bot, _ => False
  | .mem i j, s => mem (s i) (s j)
  | .eq i j, s => s i = s j
  | .and p q, s => eval mem p s ∧ eval mem q s
  | .or p q, s => eval mem p s ∨ eval mem q s
  | .imp p q, s => eval mem p s → eval mem q s
  | .all p, s => ∀ x, eval mem p (pushValue s x)
  | .ex p, s => ∃ x, eval mem p (pushValue s x)


/-- Finite list of assumptions for a natural-deduction judgement. -/
abbrev Context := List Formula

/-- Every formula in the first context occurs in the second. -/
def ContextSub (Γ Δ : Context) : Prop := ∀ a, a ∈ Γ → a ∈ Δ
/-- A deduction judgement, either a sequent or a disjunction case split. -/
inductive Row where
 | seq : Context → Formula → Row
 | branches : Context → Formula → Formula → Formula → Row
 deriving DecidableEq, Repr


/-- Lift every assumption across a newly introduced variable. -/
def shiftContext (Γ:Context):=Γ.map shift

/-- Classical first-order natural deduction, with explicit eigenvariable rules. -/
inductive ND : Row → Prop where
 | ctx {Γ a} : a ∈ Γ → ND (.seq Γ a)
 | pc (Γ a b) : ND (.seq Γ (.imp (.imp (.imp a b) a) a))
 | ii {Γ a b} : ND (.seq (a :: Γ) b) → ND (.seq Γ (.imp a b))
 | ie {Γ a b} : ND (.seq Γ (.imp a b)) → ND (.seq Γ a) → ND (.seq Γ b)
 | exp {Γ a} : ND (.seq Γ .bot) → ND (.seq Γ a)
 | ci {Γ a b} : ND (.seq Γ a) → ND (.seq Γ b) → ND (.seq Γ (.and a b))
 | ce1 {Γ a b} : ND (.seq Γ (.and a b)) → ND (.seq Γ a)
 | ce2 {Γ a b} : ND (.seq Γ (.and a b)) → ND (.seq Γ b)
 | di1 {Γ a b} : ND (.seq Γ a) → ND (.seq Γ (.or a b))
 | di2 {Γ a b} : ND (.seq Γ b) → ND (.seq Γ (.or a b))
 | branchPair {Γ a b c} : ND (.seq (a :: Γ) c) → ND (.seq (b :: Γ) c) → ND (.branches Γ a b c)
 | de {Γ a b c} : ND (.seq Γ (.or a b)) → ND (.branches Γ a b c) → ND (.seq Γ c)
 | wk {Γ Δ a} : ContextSub Γ Δ → ND (.seq Γ a) → ND (.seq Δ a)
 | allI {Γ a} : ND (.seq (shiftContext Γ) a) → ND (.seq Γ (.all a))
 | allE {Γ a} (t : Nat) : ND (.seq Γ (.all a)) → ND (.seq Γ (subst t a))
 | exI {Γ a} (t : Nat) : ND (.seq Γ (subst t a)) → ND (.seq Γ (.ex a))
 | exE {Γ a c} : ND (.seq Γ (.ex a)) → ND (.seq (a :: shiftContext Γ) (shift c)) → ND (.seq Γ c)

/-- Biconditional as the conjunction of the two implications. -/
def sourceIff (a b : Formula) := Formula.and (.imp a b) (.imp b a)

/-- Bind the stated number of variables with universal quantifiers. -/
def allPrefix : Nat → Formula → Formula
 | 0, a => a
 | n+1, a => .all (allPrefix n a)

theorem allPrefix_elim {V : Type u} {E : V → V → Prop} {p : Formula} (n : Nat) (h : ∀ env, eval E (allPrefix n p) env) :
    ∀ env, eval E p env := by
  induction n with
  | zero => exact h
  | succ n ih =>
    apply ih
    intro env
    let tail := fun i => env (i + 1)
    have same : pushValue tail (env 0) = env := by
      funext i
      cases i <;> rfl
    exact same ▸ h tail (env 0)

/-- The formula has no free variables. -/
def Closed (p:Formula):Prop:=Bound p 0
/-- A membership formula whose free variables are confined to a finite context. -/
structure ScopedFormula (depth : Nat) where
  formula : Formula
  bound : Bound formula depth

/-- A closed membership sentence, carrying its scope invariant. -/
abbrev Sentence := ScopedFormula 0

/-- Negation as implication to falsity. -/
def Neg (p:Formula):Formula:=.imp p .bot

def checkBound (p : Formula) (n : Nat) : Bool :=
  match p with
  | .bot => true
  | .mem i j | .eq i j => decide (i < n) && decide (j < n)
  | .and a b | .or a b | .imp a b => checkBound a n && checkBound b n
  | .all a | .ex a => checkBound a (n + 1)

theorem checkBound_sound (p : Formula) (n : Nat) :
    checkBound p n = true ↔ Bound p n := by
  induction p generalizing n <;> simp [checkBound, Bound, *]

/-- An axiom predicate on membership formulas. -/
abbrev Theory := AxiomSet Formula

namespace Theory

/-- A finite context of axioms proves the formula by natural deduction. -/
def Derives (T : Theory) (p : Formula) : Prop :=
  ∃ Γ : Context, (∀ q ∈ Γ, T q) ∧ ND (.seq Γ p)

def Consistent (T : Theory) : Prop := ¬T.Derives .bot

/-- Validity under every total variable assignment. This formula-level predicate is
vacuous on an empty carrier: use `SentenceTheory.NonemptyModels` for closed sentences on
possibly empty structures, or `Theory.NonemptyModel` for an inhabited model. -/
def AssignmentValid {V : Type u} (T : Theory) (E : V → V → Prop) : Prop :=
  ∀ p, T p → ∀ s : Nat → V, eval E p s

end Theory

end OpenTuring.Logic.Membership
