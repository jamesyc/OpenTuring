module
public import Std

@[expose] public section

namespace ZF155.Literal

abbrev Action := Bool × Int × Option (Fin 155)

def rows : List (Action × Action) := [
    ((true, 1, some 118), (false, -1, some 26)),
    ((false, -1, some 45), (true, -1, some 34)),
    ((true, 1, some 4), (false, -1, some 43)),
    ((false, 1, some 27), (true, -1, some 4)),
    ((false, 1, some 7), (false, 1, some 6)),
    ((true, 1, some 26), (true, -1, some 2)),
    ((false, 1, some 5), (true, -1, some 6)),
    ((false, 1, some 3), (true, 1, some 7)),
    ((false, -1, some 43), (true, -1, some 8)),
    ((false, -1, some 8), (true, -1, some 9)),
    ((false, -1, some 9), (true, -1, some 10)),
    ((false, -1, some 10), (true, -1, some 11)),
    ((false, -1, some 11), (true, -1, some 12)),
    ((false, -1, some 12), (true, -1, some 13)),
    ((false, -1, some 13), (true, -1, some 14)),
    ((false, -1, some 14), (true, -1, some 15)),
    ((false, -1, some 15), (true, -1, some 16)),
    ((false, -1, some 3), (true, -1, some 17)),
    ((false, -1, some 17), (true, -1, some 18)),
    ((false, -1, some 18), (true, -1, some 19)),
    ((false, -1, some 19), (true, -1, some 20)),
    ((false, -1, some 20), (true, -1, some 21)),
    ((false, -1, some 21), (true, -1, some 22)),
    ((false, -1, some 22), (true, -1, some 23)),
    ((false, -1, some 23), (true, -1, some 24)),
    ((false, -1, some 24), (true, -1, some 25)),
    ((false, 1, some 139), (true, 1, some 26)),
    ((true, 1, some 28), (true, 1, some 27)),
    ((false, -1, some 27), (false, 1, some 139)),
    ((false, 1, some 26), (true, -1, some 133)),
    ((false, 1, some 26), (true, -1, some 31)),
    ((false, -1, some 88), (true, -1, some 133)),
    ((true, 1, some 125), (false, -1, some 25)),
    ((false, 1, some 110), (false, -1, some 23)),
    ((false, -1, some 32), (true, -1, some 42)),
    ((false, 1, some 148), (true, -1, some 138)),
    ((true, 1, some 20), (true, -1, some 35)),
    ((false, -1, some 36), (true, -1, some 109)),
    ((false, -1, some 37), (true, -1, some 136)),
    ((false, -1, some 104), (true, -1, some 70)),
    ((false, -1, some 140), (true, -1, some 134)),
    ((false, 1, some 96), (false, -1, some 11)),
    ((false, -1, some 41), (false, -1, some 22)),
    ((true, -1, some 2), (true, -1, some 43)),
    ((false, 1, some 89), (false, -1, some 98)),
    ((false, -1, some 135), (true, -1, some 47)),
    ((false, -1, some 1), (true, -1, some 120)),
    ((false, -1, some 130), (true, -1, some 106)),
    ((false, -1, some 47), (true, 1, some 50)),
    ((false, -1, some 66), (true, -1, some 51)),
    ((false, -1, some 52), (true, -1, some 62)),
    ((false, -1, some 127), (true, 1, some 50)),
    ((false, -1, some 39), (true, -1, some 40)),
    ((false, -1, some 146), (true, -1, some 113)),
    ((true, 1, some 138), (true, -1, some 140)),
    ((false, -1, some 71), (true, -1, some 142)),
    ((false, -1, some 50), (true, 1, some 77)),
    ((false, -1, some 150), (true, -1, some 153)),
    ((false, -1, some 78), (true, -1, some 67)),
    ((false, -1, some 77), (true, -1, some 148)),
    ((false, -1, some 122), (true, -1, some 122)),
    ((false, -1, some 46), (true, -1, some 45)),
    ((false, 1, some 51), (true, -1, some 119)),
    ((false, -1, some 119), (true, -1, some 137)),
    ((false, -1, some 54), (true, -1, some 84)),
    ((false, -1, some 120), (true, -1, some 136)),
    ((false, -1, some 147), (true, -1, some 74)),
    ((false, -1, some 54), (true, 1, some 74)),
    ((false, -1, some 72), (true, -1, some 118)),
    ((false, -1, some 144), (true, -1, some 113)),
    ((false, -1, some 76), (true, -1, some 123)),
    ((false, -1, some 154), (true, -1, some 38)),
    ((false, -1, some 151), (true, -1, some 124)),
    ((false, -1, some 126), (true, -1, some 103)),
    ((false, -1, some 142), (true, 1, some 116)),
    ((false, -1, some 128), (true, -1, some 117)),
    ((false, -1, some 38), (true, -1, some 119)),
    ((false, -1, some 116), (true, -1, some 126)),
    ((false, -1, some 53), (true, -1, some 149)),
    ((false, -1, some 68), (true, -1, some 56)),
    ((false, -1, some 79), (false, -1, some 22)),
    ((false, -1, some 48), (true, -1, some 80)),
    ((false, -1, some 33), (true, -1, some 81)),
    ((false, -1, some 82), (false, -1, some 22)),
    ((false, -1, some 110), (true, 1, some 48)),
    ((false, -1, some 84), (true, -1, some 83)),
    ((false, -1, some 85), (true, -1, some 115)),
    ((false, 1, some 97), (true, -1, some 86)),
    ((false, -1, some 87), (true, -1, some 102)),
    ((true, 1, some 90), (true, -1, some 91)),
    ((false, 1, some 93), (false, -1, some 21)),
    ((true, 1, some 110), (true, -1, some 0)),
    ((false, -1, some 89), (true, 1, some 108)),
    ((false, 1, some 130), (true, -1, some 96)),
    ((false, -1, some 132), (true, -1, some 32)),
    ((true, 1, some 13), (false, 1, some 21)),
    ((false, -1, some 114), (false, 1, some 19)),
    ((false, -1, some 41), (false, 1, some 25)),
    ((true, 1, some 10), (false, 1, some 21)),
    ((false, 1, some 74), (true, -1, some 142)),
    ((true, -1, some 143), (false, -1, some 123)),
    ((true, 1, none), (true, -1, some 130)),
    ((false, -1, some 65), (true, -1, some 101)),
    ((false, -1, some 69), (true, -1, some 135)),
    ((false, -1, some 95), (true, -1, some 90)),
    ((true, 1, some 15), (false, -1, some 25)),
    ((true, -1, some 16), (false, -1, some 20)),
    ((false, -1, some 106), (true, -1, some 32)),
    ((true, -1, some 25), (true, -1, some 107)),
    ((false, -1, some 108), (false, -1, some 11)),
    ((false, -1, some 120), (true, -1, some 97)),
    ((false, -1, some 91), (true, 1, some 98)),
    ((false, -1, some 67), (true, -1, some 76)),
    ((false, -1, some 138), (true, -1, some 70)),
    ((true, 1, some 106), (true, -1, some 94)),
    ((false, -1, some 134), (true, -1, some 100)),
    ((false, -1, some 69), (true, -1, some 49)),
    ((false, -1, some 38), (true, 1, some 59)),
    ((false, -1, some 57), (true, -1, some 105)),
    ((false, -1, some 34), (true, -1, some 141)),
    ((true, -1, some 15), (true, 1, some 121)),
    ((false, -1, some 105), (true, -1, some 33)),
    ((false, -1, some 99), (true, 1, some 124)),
    ((false, -1, some 121), (true, -1, some 141)),
    ((false, -1, some 142), (true, 1, some 73)),
    ((false, 1, some 15), (true, 1, some 111)),
    ((false, -1, some 35), (true, -1, some 64)),
    ((false, -1, some 137), (true, -1, some 123)),
    ((false, -1, some 112), (true, -1, some 64)),
    ((false, -1, some 145), (true, -1, some 60)),
    ((false, -1, some 92), (false, -1, some 91)),
    ((false, 1, some 139), (true, 1, some 139)),
    ((true, -1, some 16), (true, 1, some 136)),
    ((false, 1, some 26), (true, -1, some 30)),
    ((false, -1, some 32), (true, -1, some 104)),
    ((false, 1, some 126), (true, -1, some 38)),
    ((false, -1, some 98), (true, -1, some 96)),
    ((false, -1, some 35), (true, 1, some 122)),
    ((true, 1, some 138), (false, -1, some 11)),
    ((false, -1, some 29), (true, 1, some 131)),
    ((false, -1, some 38), (true, -1, some 123)),
    ((false, -1, some 109), (true, -1, some 132)),
    ((false, 1, some 67), (true, 1, some 128)),
    ((false, -1, some 125), (false, -1, some 44)),
    ((false, 1, some 128), (true, -1, some 112)),
    ((false, -1, some 73), (true, -1, some 113)),
    ((false, -1, some 59), (true, -1, some 99)),
    ((false, -1, some 142), (true, -1, some 71)),
    ((false, -1, some 117), (true, 1, some 103)),
    ((false, -1, some 55), (true, -1, some 137)),
    ((false, -1, some 129), (true, -1, some 58)),
    ((false, -1, some 61), (true, -1, some 63)),
    ((false, -1, some 62), (true, 1, some 137)),
    ((false, -1, some 75), (true, -1, some 142)),
    ((false, -1, some 152), (true, -1, some 62))]

def lookup (q : Fin 155) (b : Bool) : Action :=
  let row := rows[q.val]'(show q.val < 155 from q.isLt)
  if b then row.2 else row.1

abbrev Configuration := Option (Fin 155) × Int × (Int → Bool)

def tick (s : Configuration) : Configuration :=
  match s.1 with
  | none => s
  | some q =>
    let x := s.2.1
    let tape := s.2.2
    let action := lookup q (tape x)
    (action.2.2, x + action.2.1, fun i => if i = x then action.1 else tape i)

def run (n : Nat) : Configuration :=
  Nat.repeat tick n (some 0, 0, fun _ => false)

end ZF155.Literal

-- Turing/Logic/AxiomSet.lean
section
namespace Turing.Logic

abbrev AxiomSet (Sentence : Sort u) := Sentence → Prop

namespace AxiomSet
variable {S : Sort u} {T : Sort v}

/-- Combine any two axiom packages: individual sentences, schemas, or theories. -/
def extend (base extra : AxiomSet S) : AxiomSet S := fun p => base p ∨ extra p

def adjoin (base : AxiomSet S) (sentence : S) : AxiomSet S :=
  extend base (· = sentence)

/-- Inclusion of the base in a theory with one adjoined sentence. -/
theorem mem_adjoin_base {base : AxiomSet S} {sentence p : S} (h : base p) :
    adjoin base sentence p := .inl h

/-- The sentence named by an extension is an axiom of that extension. -/
theorem mem_adjoin_sentence (base : AxiomSet S) (sentence : S) :
    adjoin base sentence sentence := .inr rfl

/-- Check any property on an adjoined theory without depending on its representation. -/
theorem forall_adjoin_iff (base : AxiomSet S) (sentence : S) (property : S → Prop) :
    (∀ p, adjoin base sentence p → property p) ↔
      (∀ p, base p → property p) ∧ property sentence :=
  ⟨fun h => ⟨fun p hp => h p (mem_adjoin_base hp), h sentence (mem_adjoin_sentence base sentence)⟩,
    fun h p hp => hp.elim (h.1 p) (fun same => same.symm ▸ h.2)⟩

/-- Translate every axiom through a selected syntax map. -/
def map (translate : S → T) (axioms : AxiomSet S) : AxiomSet T :=
  fun q => ∃ p, axioms p ∧ translate p = q

theorem map_extend (translate : S → T) (base extra : AxiomSet S) :
    map translate (extend base extra) = extend (map translate base) (map translate extra) := by
  funext q
  apply propext
  constructor
  · rintro ⟨p, hp | hp, eq⟩
    · exact .inl ⟨p, hp, eq⟩
    · exact .inr ⟨p, hp, eq⟩
  · rintro (⟨p, hp, eq⟩ | ⟨p, hp, eq⟩)
    · exact ⟨p, .inl hp, eq⟩
    · exact ⟨p, .inr hp, eq⟩

theorem map_adjoin (translate : S → T) (base : AxiomSet S) (sentence : S) :
    map translate (adjoin base sentence) = adjoin (map translate base) (translate sentence) := by
  funext q
  apply propext
  constructor
  · rintro ⟨p, hp | rfl, eq⟩
    · exact .inl ⟨p, hp, eq⟩
    · exact .inr eq.symm
  · rintro (⟨p, hp, eq⟩ | rfl)
    · exact ⟨p, .inl hp, eq⟩
    · exact ⟨sentence, .inr rfl, rfl⟩

end AxiomSet
end Turing.Logic
end

-- Turing/Logic/Membership.lean
section
namespace Turing.Logic.Membership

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

end Turing.Logic.Membership
end

-- Turing/Logic/Membership/Equality.lean
section
namespace Turing.Logic.Membership

/-- Equality reflexivity. -/
def fixedRefl : Formula := (.all (.eq 0 0))

/-- Equality symmetry. -/
def fixedSym : Formula := (.all (.all (.imp (.eq 1 0) (.eq 0 1))))

/-- Equality transitivity. -/
def fixedTrans : Formula := (.all (.all (.all (.imp (.eq 2 1) (.imp (.eq 1 0) (.eq 2 0))))))

/-- Membership respects equality in both arguments. -/
def fixedEqElem : Formula := (.all (.all (.all (.all (.imp (.eq 3 1) (.imp (.eq 2 0) (.imp (.mem 3 2) (.mem 1 0))))))))

variable {V : Type u} (mem : V → V → Prop)

@[simp] theorem eval_fixedRefl (env : Nat → V) : eval mem fixedRefl env := by
  simp [fixedRefl, eval]

@[simp] theorem eval_fixedSym (env : Nat → V) : eval mem fixedSym env := by
  simp only [fixedSym, eval, pushValue]
  exact fun x y h => h.symm

@[simp] theorem eval_fixedTrans (env : Nat → V) : eval mem fixedTrans env := by
  simp only [fixedTrans, eval, pushValue]
  exact fun x y z h₁ h₂ => h₁.trans h₂

@[simp] theorem eval_fixedEqElem (env : Nat → V) : eval mem fixedEqElem env := by
  simp only [fixedEqElem, eval, pushValue]
  intro x y z w hx hy h
  simpa only [← hx, ← hy] using h

end Turing.Logic.Membership
end

-- Turing/SetTheory/Axioms.lean
section
namespace Turing.SetTheory.Axioms
open Turing.Logic.Membership

/-- Extensionality. -/
def fixedExt : Formula := (.all (.all (.imp (.all (.imp (.mem 0 2) (.mem 0 1))) (.imp (.all (.imp (.mem 0 1) (.mem 0 2))) (.eq 1 0)))))

/-- Empty set. -/
def fixedEmpty : Formula := (.ex (.all (.imp (.mem 0 1) (.bot))))

/-- Pairing. -/
def fixedPair : Formula := (.all (.all (.ex (.all (.and (.imp (.mem 0 1) (.or (.eq 0 3) (.eq 0 2))) (.imp (.or (.eq 0 3) (.eq 0 2)) (.mem 0 1)))))))

/-- Union. -/
def fixedUnion : Formula := (.all (.ex (.all (.and (.imp (.mem 0 1) (.ex (.and (.mem 0 3) (.mem 1 0)))) (.imp (.ex (.and (.mem 0 3) (.mem 1 0))) (.mem 0 1))))))

/-- Power set. -/
def fixedPower : Formula := (.all (.ex (.all (.and (.imp (.mem 0 1) (.all (.imp (.mem 0 1) (.mem 0 3)))) (.imp (.all (.imp (.mem 0 1) (.mem 0 3))) (.mem 0 1))))))

/-- Existence of the least inductive set. -/
def fixedOmega : Formula := (.ex (.and (.and (.ex (.and (.all (.imp (.mem 0 1) (.bot))) (.mem 0 1))) (.all (.imp (.mem 0 1) (.ex (.and (.all (.and (.imp (.mem 0 1) (.or (.mem 0 2) (.eq 0 2))) (.imp (.or (.mem 0 2) (.eq 0 2)) (.mem 0 1)))) (.mem 0 2)))))) (.all (.imp (.and (.ex (.and (.all (.imp (.mem 0 1) (.bot))) (.mem 0 1))) (.all (.imp (.mem 0 1) (.ex (.and (.all (.and (.imp (.mem 0 1) (.or (.mem 0 2) (.eq 0 2))) (.imp (.or (.mem 0 2) (.eq 0 2)) (.mem 0 1)))) (.mem 0 2)))))) (.all (.imp (.mem 0 2) (.mem 0 1)))))))

/-- Foundation. -/
def fixedFoundation : Formula := (.all (.imp (.ex (.mem 0 1)) (.ex (.and (.mem 0 1) (.all (.imp (.mem 0 1) (.imp (.mem 0 2) (.bot))))))))


/-- For each set, a subset contains exactly those members satisfying the body. -/
def separationFormula (body : Formula) := Formula.all (.ex (.all
 (sourceIff (.mem 0 1) (.and (.mem 0 2) body))))
/-- There is exactly one output for each input in the domain set. -/
def functionalityFormula (a b : Formula) := Formula.all (.all (.all
 (.imp a (.imp b (.eq 1 0)))))
/-- A functional property on a set has a set of output values. -/
def replacementFormula (a b c : Formula) := Formula.imp (functionalityFormula a b)
 (.all (.ex (.all (sourceIff (.mem 0 1) (.ex (.and (.mem 0 3) c))))))
/-- Put the separation element in the innermost slot and shift parameters past the set variables. -/
def sepIndex (i : Nat) := if i=0 then 0 else i+2
/-- Place the replacement input and output under the existence binders. -/
def repAIndex (i : Nat) := if i=0 then 2 else if i=1 then 1 else i+1
/-- Place the replacement input and output under the uniqueness binders. -/
def repBIndex (i : Nat) := if i=0 then 2 else if i=1 then 0 else i+1
/-- Place the replacement input and output under the image-set binders. -/
def repCIndex (i : Nat) := if i=0 then 0 else if i=1 then 1 else i+2

/-- Close the separation instance over all of its parameters. -/
def separationSchema (n : Nat) (phi : Formula) := allPrefix n (separationFormula (rename sepIndex phi))
/-- Close the replacement instance over all of its parameters. -/
def replacementSchema (n : Nat) (phi : Formula) := allPrefix n
 (replacementFormula (rename repAIndex phi) (rename repBIndex phi) (rename repCIndex phi))


end Turing.SetTheory.Axioms
end

-- Turing/Theory/ZF/Axioms.lean
section
open Turing.SetTheory.Axioms
open Turing.Logic.Membership
universe u

namespace Turing.Theory.ZF

open Turing.Logic.Membership

/-- All fixed axioms, including logical equality, omega, and foundation. -/
def FixedAxiom (p:Formula):Prop:=
 p=fixedRefl ∨ p=fixedSym ∨ p=fixedTrans ∨ p=fixedEqElem ∨ p=fixedExt ∨
 p=fixedEmpty ∨ p=fixedPair ∨ p=fixedUnion ∨ p=fixedPower ∨ p=fixedOmega ∨ p=fixedFoundation
/-- Full standard schemas, with arbitrary finite parameter lists. -/
def Axiom (p:Formula):Prop:= FixedAxiom p ∨
 (∃ n body,Bound body (n+1) ∧ p=separationSchema n body) ∨
 (∃ n body,Bound body (n+2) ∧ p=replacementSchema n body)
/-- A finite list of ZF axioms derives the formula in classical first-order logic. -/
def Provable (p : Formula) : Prop := Turing.Logic.Membership.Theory.Derives Axiom p
/-- The ZF axioms do not derive falsity. -/
def Consistent : Prop := Turing.Logic.Membership.Theory.Consistent Axiom
/-- Nonemptiness is separately required at every quantified model use. -/
def Model {V : Type u} (E : V → V → Prop) : Prop :=
  Turing.Logic.Membership.Theory.AssignmentValid Axiom E

end Turing.Theory.ZF
end

-- Turing/Machine/Binary/Transition.lean
section
namespace Turing.Machine.Binary

inductive Direction | left | right
  deriving DecidableEq, Repr

structure Action (Q : Type u) where
  write : Bool
  direction : Direction
  next : Q
  deriving DecidableEq

/-- Construct a literal action after checking its natural-number destination. -/
def Action.checked {n : Nat} (write : Bool) (direction : Direction) (target : Nat)
    (valid : target < n := by decide) : Action (Fin n) :=
  ⟨write, direction, ⟨target, valid⟩⟩

abbrev Transition (Q : Type u) := Q → Bool → Option (Action Q)

end Turing.Machine.Binary
end

-- Turing/SetTheory/Arithmetic/Internal.lean
section
namespace Turing.SetTheory.Arithmetic
section InternalSets
variable {V : Type u} (E : V → V → Prop)
/-- The empty set has no members. -/
def Empty (a : V) : Prop := ∀ x, ¬ E x a
/-- Von Neumann successor, obtained by adjoining the set to itself. -/
def Succ (a b : V) : Prop := ∀ x, E x b ↔ E x a ∨ x = a
/-- The unordered pair of two sets, allowing equal operands. -/
def Pair (a b p : V) : Prop := ∀ x, E x p ↔ x = a ∨ x = b
/-- Kuratowski ordered pair, the set containing the singleton and unordered pair. -/
def OrderedPair (a b p : V) : Prop :=
 ∃ aa ab, Pair E a a aa ∧ Pair E a b ab ∧ Pair E aa ab p
/-- The set of ordered pairs `f` contains the pair with input `x` and output `y`. -/
def At (f x y : V) : Prop := ∃ p, E p f ∧ OrderedPair E x y p
/-- The function and its domain are elements of the model, not external maps. -/
def FunctionOn (f domain : V) : Prop :=
 (∀ x, E x domain → ∃ y, At E f x y ∧ ∀ z, At E f x z → z = y) ∧
 (∀ p, E p f → ∃ x y, E x domain ∧ OrderedPair E x y p)
/-- An inductive set contains the empty set and is closed under successor. -/
def Inductive (a : V) : Prop :=
 (∃ z, Empty E z ∧ E z a) ∧ ∀ x, E x a → ∃ y, Succ E x y ∧ E y a
/-- The least inductive set in the model. -/
def Omega (w : V) : Prop :=
 Inductive E w ∧ ∀ a, Inductive E a → ∀ x, E x w → E x a
/-- Meaningful on actual ZF models, where a unique omega exists. -/
def NatObject (x : V) : Prop := ∃ w, Omega E w ∧ E x w
/-- The model’s value of an external numeral, built by finitely many successors. -/
def Numeral : Nat → V → Prop
 | 0, x => Empty E x
 | n + 1, x => ∃ y, Numeral n y ∧ Succ E y x
/-- Internal finite recursion, including nonstandard finite lengths. -/
def Add (a b c : V) : Prop :=
 NatObject E a ∧ NatObject E b ∧ NatObject E c ∧
 ∃ z domain f, Empty E z ∧ Succ E b domain ∧ FunctionOn E f domain ∧
 At E f z a ∧ At E f b c ∧
 (∀ i x, E i domain → At E f i x → NatObject E x) ∧
 ∀ i, E i b → ∃ j x y, Succ E i j ∧ At E f i x ∧ At E f j y ∧ Succ E x y
/-- Multiplication defined by finite recursion over the model’s naturals. -/
def Mul (a b c : V) : Prop :=
 NatObject E a ∧ NatObject E b ∧ NatObject E c ∧
 ∃ z domain f, Empty E z ∧ Succ E b domain ∧ FunctionOn E f domain ∧
 At E f z z ∧ At E f b c ∧
 (∀ i x, E i domain → At E f i x → NatObject E x) ∧
 ∀ i, E i b → ∃ j x y, Succ E i j ∧ At E f i x ∧ At E f j y ∧ Add E x a y
/-- y = bit + 2*x, using arithmetic internal to the set model. -/
def BitCons (bit : Bool) (x y : V) : Prop :=
 ∃ b two twice, Numeral E (if bit then 1 else 0) b ∧ Numeral E 2 two ∧
 Mul E two x twice ∧ Add E b twice y

end InternalSets
end Turing.SetTheory.Arithmetic
end

-- Turing/Logic/History.lean
section
namespace Turing.Logic.FirstOrder.Internal

/-! A run is a function graph indexed by the model's finite ordinals. -/

section InternalSets
variable {V : Type u} (E : V → V → Prop)
open Turing.SetTheory.Arithmetic

structure Configuration (V : Type u) where
  state : V
  left : V
  right : V

/-- Triple `(state, (left, right))` of internal natural numbers. -/
def ConfigurationCode (c : Configuration V) (code : V) : Prop :=
  NatObject E c.state ∧ NatObject E c.left ∧ NatObject E c.right ∧
    ∃ tapes, OrderedPair E c.left c.right tapes ∧ OrderedPair E c.state tapes code

def Move (read write right : Bool) (next : Nat) (s t : Configuration V) : Prop :=
  ∃ tail, BitCons E read tail s.right ∧ Numeral E next t.state ∧
    if right then BitCons E write s.left t.left ∧ t.right = tail
    else ∃ left head middle, BitCons E head left s.left ∧ t.left = left ∧
      BitCons E write tail middle ∧ BitCons E head middle t.right

end InternalSets
end Turing.Logic.FirstOrder.Internal
end

-- Turing/SetTheory/BinaryHistory.lean
section
namespace Turing.SetTheory.Arithmetic
open Turing.Logic.FirstOrder
open Turing.Machine.Binary (Transition)

variable {V : Type u} (E : V → V → Prop)

def TapeMove (read write : Bool) (direction : Turing.Machine.Binary.Direction) (l r l' r' : V) : Prop :=
  ∃ t, BitCons E read t r ∧
    match direction with
    | .right => BitCons E write l l' ∧ r' = t
    | .left => ∃ bit : Bool, ∃ middle,
        BitCons E bit l' l ∧ BitCons E write t middle ∧ BitCons E bit middle r'

theorem move_iff (read write : Bool) (direction : Turing.Machine.Binary.Direction) (next : Nat)
    (s t : Internal.Configuration V) :
    Internal.Move E read write (match direction with | .right => true | .left => false) next s t ↔
      Numeral E next t.state ∧ TapeMove E read write direction s.left s.right t.left t.right := by
  cases direction with
  | right =>
    simp only [Internal.Move, TapeMove, ite_true]
    constructor
    · rintro ⟨tail, readOk, stateOk, rest⟩
      exact ⟨stateOk, tail, readOk, rest⟩
    · rintro ⟨stateOk, tail, readOk, rest⟩
      exact ⟨tail, readOk, stateOk, rest⟩
  | left =>
    simp only [Internal.Move, TapeMove, Bool.false_eq_true, ite_false]
    constructor
    · rintro ⟨tail, readOk, stateOk, left, bit, middle, leftOk, eq, rest⟩
      subst left
      exact ⟨stateOk, tail, readOk, bit, middle, leftOk, rest⟩
    · rintro ⟨stateOk, tail, readOk, bit, middle, leftOk, rest⟩
      exact ⟨tail, readOk, stateOk, t.left, bit, middle, leftOk, rfl, rest⟩

def BinaryStep {Q : Type v} (code : Q → Nat) (table : Transition Q)
    (s t : Internal.Configuration V) : Prop :=
  ∃ q : Q, ∃ b : Bool, ∃ action, table q b = some action ∧ Numeral E (code q) s.state ∧
    Internal.Move E b action.write
      (match action.direction with | .right => true | .left => false) (code action.next) s t

def EdgeAt (step : Internal.Configuration V → Internal.Configuration V → Prop)
    (qs ls rs i j : V) : Prop :=
  ∃ q l r q' l' r', At E qs i q ∧ At E ls i l ∧ At E rs i r ∧
    At E qs j q' ∧ At E ls j l' ∧ At E rs j r' ∧ step ⟨q, l, r⟩ ⟨q', l', r'⟩

/-- The graphs record an initial configuration, a sequence of successful
transitions, and a terminal configuration. The initial predicate can also
refer to the model object chosen as time zero. -/
def HaltingHistory (step : Internal.Configuration V → Internal.Configuration V → Prop)
    (initial : V → Internal.Configuration V → Prop)
    (terminal : Internal.Configuration V → Prop) : Prop :=
  ∃ k dom z qs ls rs, NatObject E k ∧ Succ E k dom ∧ Empty E z ∧
    FunctionOn E qs dom ∧ FunctionOn E ls dom ∧ FunctionOn E rs dom ∧
    (∃ q l r, At E qs z q ∧ At E ls z l ∧ At E rs z r ∧ initial z ⟨q, l, r⟩) ∧
    (∀ i, E i k → ∃ j, Succ E i j ∧ EdgeAt E step qs ls rs i j) ∧
    ∃ q l r, At E qs k q ∧ At E ls k l ∧ At E rs k r ∧ terminal ⟨q, l, r⟩

theorem haltingHistory_congr
    {step : Internal.Configuration V → Internal.Configuration V → Prop}
    {initial initial' : V → Internal.Configuration V → Prop}
    {terminal terminal' : Internal.Configuration V → Prop}
    (starts : ∀ z c, Empty E z → (initial z c ↔ initial' z c))
    (stops : ∀ c, terminal c ↔ terminal' c) :
    HaltingHistory E step initial terminal ↔ HaltingHistory E step initial' terminal' := by
  constructor
  · rintro ⟨k, dom, z, qs, ls, rs, hk, hd, hz, hq, hl, hr, beginRun, edges, endRun⟩
    obtain ⟨q, l, r, aq, al, ar, first⟩ := beginRun
    obtain ⟨q', l', r', aq', al', ar', last⟩ := endRun
    exact ⟨k, dom, z, qs, ls, rs, hk, hd, hz, hq, hl, hr,
      ⟨q, l, r, aq, al, ar, (starts _ _ hz).mp first⟩, edges,
      ⟨q', l', r', aq', al', ar', (stops _).mp last⟩⟩
  · rintro ⟨k, dom, z, qs, ls, rs, hk, hd, hz, hq, hl, hr, beginRun, edges, endRun⟩
    obtain ⟨q, l, r, aq, al, ar, first⟩ := beginRun
    obtain ⟨q', l', r', aq', al', ar', last⟩ := endRun
    exact ⟨k, dom, z, qs, ls, rs, hk, hd, hz, hq, hl, hr,
      ⟨q, l, r, aq, al, ar, (starts _ _ hz).mpr first⟩, edges,
      ⟨q', l', r', aq', al', ar', (stops _).mpr last⟩⟩

end Turing.SetTheory.Arithmetic
end

-- Turing/Logic/BinaryHaltingFormula.lean
section
open Turing.Logic.Membership
namespace Turing.SetTheory.Arithmetic

open Turing.Logic.FirstOrder
open Turing.Machine.Binary (Transition)

variable {V : Type u} (E : V → V → Prop)

def BlankStart (start : Nat) (zero : V) (c : Turing.Logic.FirstOrder.Internal.Configuration V) : Prop :=
  (if start = 0 then c.state = zero else Numeral E start c.state) ∧
    c.left = zero ∧ c.right = zero

/-- The current state and scanned bit select an undefined entry. -/
def MissingBinaryRow {Q : Type v} (code : Q → Nat) (table : Transition Q)
    (c : Turing.Logic.FirstOrder.Internal.Configuration V) : Prop :=
  ∃ q b tail, table q b = none ∧ Numeral E (code q) c.state ∧ BitCons E b tail c.right

end Turing.SetTheory.Arithmetic
end

-- ZF155/formalization/ZF155/Statement.lean
section
namespace ZF155
open Turing.Logic.Membership Turing.SetTheory.Arithmetic

/-- The partial transition table read directly from the challenge rows. -/
def literalTable : Turing.Machine.Binary.Transition (Fin 155) := fun q b =>
  let action := Literal.lookup q b
  action.2.2.map fun next => ⟨action.1, if action.2.1 = 1 then .right else .left, next⟩

/-- The sentence must express this exact machine's internal blank-tape
halting history in every membership structure, at every assignment. -/
def RepresentsHalting (p : Formula) : Prop :=
  Closed p ∧ ∀ (V : Type) (E : V → V → Prop) (s : Nat → V),
    eval E p s ↔ HaltingHistory E (BinaryStep E Fin.val literalTable)
      (BlankStart E 0) (MissingBinaryRow E Fin.val literalTable)

end ZF155
end

theorem ZF155.blank_tape_nonhalting (n : Nat) : (ZF155.Literal.run n).1 ≠ none := by
  sorry

open Turing.Logic.Membership Turing.Theory.ZF in
theorem ZF155.independent :
    ∃ H, ZF155.RepresentsHalting H ∧ ¬ Provable H ∧ ¬ Provable (Neg H) := by
  sorry
