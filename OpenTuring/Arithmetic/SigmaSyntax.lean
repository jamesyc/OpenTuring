module
@[expose] public section

namespace OpenTuring.Arithmetic.Syntax

inductive ArithTerm where
 | zero | one
 | var (index:Nat)
 | add (left right:ArithTerm)
 | mul (left right:ArithTerm)
inductive SigmaFormula where
 | atom (left right:ArithTerm) (equality positive:Bool)
 | conj (left right:SigmaFormula)
 | disj (left right:SigmaFormula)
 | exists_ (body:SigmaFormula)
 | forallLt (bound:ArithTerm) (body:SigmaFormula)

/-- The two relation symbols in the restricted arithmetic syntax. -/
inductive AtomRelation | equal | lessThan

inductive Polarity | positive | negative

/-- Named constructor for the historical two-bit representation. -/
def SigmaFormula.literal (relation : AtomRelation) (polarity : Polarity)
    (left right : ArithTerm) : SigmaFormula :=
  .atom left right (match relation with | .equal => true | .lessThan => false)
    (match polarity with | .positive => true | .negative => false)

/-- Constructors for translating arithmetic syntax into another representation. -/
structure ArithTerm.Constructors (α : Type u) where
  zero : α
  one : α
  var : Nat → α
  add : α → α → α
  mul : α → α → α

def ArithTerm.fold (c : ArithTerm.Constructors α) : ArithTerm → α
  | .zero => c.zero
  | .one => c.one
  | .var i => c.var i
  | .add a b => c.add (a.fold c) (b.fold c)
  | .mul a b => c.mul (a.fold c) (b.fold c)

structure SigmaFormula.Constructors (α : Type u) (β : Type v) where
  atom : α → α → Bool → Bool → β
  conj : β → β → β
  disj : β → β → β
  exists_ : β → β
  forallLt : α → β → β

def SigmaFormula.fold (term : ArithTerm → α) (c : SigmaFormula.Constructors α β) : SigmaFormula → β
  | .atom a b eq pos => c.atom (term a) (term b) eq pos
  | .conj p q => c.conj (p.fold term c) (q.fold term c)
  | .disj p q => c.disj (p.fold term c) (q.fold term c)
  | .exists_ p => c.exists_ (p.fold term c)
  | .forallLt t p => c.forallLt (term t) (p.fold term c)

def ArithTerm.bound : ArithTerm→Nat→Prop
 | .zero,_ | .one,_=>True
 | .var i,n=>i<n
 | .add p q,n | .mul p q,n=>p.bound n ∧ q.bound n
def SigmaFormula.bound : SigmaFormula→Nat→Prop
 | .atom p q _ _,n=>p.bound n ∧ q.bound n
 | .conj p q,n | .disj p q,n=>p.bound n ∧ q.bound n
 | .exists_ p,n=>p.bound (n+1)
 | .forallLt t p,n=>t.bound n ∧ p.bound (n+1)
def ArithTerm.value {V : Type u} [Zero V] [One V] [Add V] [Mul V] :
    ArithTerm → (Nat → V) → V
 | .zero,_=>0 | .one,_=>1 | .var i,s=>s i
 | .add p q,s=>p.value s+q.value s
 | .mul p q,s=>p.value s*q.value s

def SigmaFormula.value {V : Type u} [Zero V] [One V] [Add V] [Mul V] [LT V] :
    SigmaFormula → (Nat → V) → Prop
 | .atom p q eq pos,s=>
   let P:=if eq then p.value s=q.value s else p.value s<q.value s
   if pos then P else ¬P
 | .conj p q,s=>p.value s ∧ q.value s
 | .disj p q,s=>p.value s ∨ q.value s
 | .exists_ p,s=>∃x,p.value (fun | 0 => x | n + 1 => s n)
 | .forallLt b p,s=>∀x,x<b.value s→p.value (fun | 0 => x | n + 1 => s n)


end OpenTuring.Arithmetic.Syntax
