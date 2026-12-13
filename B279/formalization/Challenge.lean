module
public import Std
public import Mathlib.Computability.TuringMachine.Tape
public import Mathlib.Data.Fin.Embedding

@[expose] public section

/-! Standalone comparison statement for the current interfaces. Regenerate with
`python3 scripts/generate_challenge.py --write`. Preservation of the original
published predicates is checked in `Berkeley_279.PublishedStatementEquivalence`. -/

-- OpenTuring/Logic/AxiomSet.lean
section
namespace OpenTuring.Logic
abbrev AxiomSet (Sentence : Sort u) := Sentence → Prop
namespace AxiomSet
variable {S : Sort u} {T : Sort v}
def extend (base extra : AxiomSet S) : AxiomSet S := fun p => base p ∨ extra p
def adjoin (base : AxiomSet S) (sentence : S) : AxiomSet S :=
  extend base (· = sentence)
end AxiomSet
end OpenTuring.Logic
end

-- OpenTuring/Logic/Membership.lean
section
namespace OpenTuring.Logic.Membership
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
def lift (σ : Nat → Nat) : Nat → Nat
 | 0 => 0
 | n+1 => σ n + 1
def rename (σ : Nat → Nat) : Formula → Formula
 | .bot => .bot
 | .mem i j => .mem (σ i) (σ j)
 | .eq i j => .eq (σ i) (σ j)
 | .and a b => .and (rename σ a) (rename σ b)
 | .or a b => .or (rename σ a) (rename σ b)
 | .imp a b => .imp (rename σ a) (rename σ b)
 | .all a => .all (rename (lift σ) a)
 | .ex a => .ex (rename (lift σ) a)
def shift (a:Formula) := rename Nat.succ a
def substMap (t:Nat) : Nat→Nat | 0=>t | n+1=>n
def subst (t:Nat) (a:Formula) := rename (substMap t) a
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
def pushValue {α : Type u} (s : Nat → α) (x : α) : Nat → α
  | 0 => x
  | n + 1 => s n
def eval {α : Type u} (mem : α → α → Prop) : Formula → (Nat → α) → Prop
  | .bot, _ => False
  | .mem i j, s => mem (s i) (s j)
  | .eq i j, s => s i = s j
  | .and p q, s => eval mem p s ∧ eval mem q s
  | .or p q, s => eval mem p s ∨ eval mem q s
  | .imp p q, s => eval mem p s → eval mem q s
  | .all p, s => ∀ x, eval mem p (pushValue s x)
  | .ex p, s => ∃ x, eval mem p (pushValue s x)
abbrev Context := List Formula
def ContextSub (Γ Δ : Context) : Prop := ∀ a, a ∈ Γ → a ∈ Δ
inductive Row where
 | seq : Context → Formula → Row
 | branches : Context → Formula → Formula → Formula → Row
 deriving DecidableEq, Repr
def shiftContext (Γ:Context):=Γ.map shift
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
def sourceIff (a b : Formula) := Formula.and (.imp a b) (.imp b a)
def allPrefix : Nat → Formula → Formula
 | 0, a => a
 | n+1, a => .all (allPrefix n a)
def Closed (p:Formula):Prop:=Bound p 0
def Neg (p:Formula):Formula:=.imp p .bot
abbrev Theory := AxiomSet Formula
namespace Theory
def Derives (T : Theory) (p : Formula) : Prop :=
  ∃ Γ : Context, (∀ q ∈ Γ, T q) ∧ ND (.seq Γ p)
def Consistent (T : Theory) : Prop := ¬T.Derives .bot
def AssignmentValid {V : Type u} (T : Theory) (E : V → V → Prop) : Prop :=
  ∀ p, T p → ∀ s : Nat → V, eval E p s
end Theory
end OpenTuring.Logic.Membership
end

-- OpenTuring/Logic/Membership/Equality.lean
section
namespace OpenTuring.Logic.Membership
def fixedRefl : Formula := (.all (.eq 0 0))
def fixedSym : Formula := (.all (.all (.imp (.eq 1 0) (.eq 0 1))))
def fixedTrans : Formula := (.all (.all (.all (.imp (.eq 2 1) (.imp (.eq 1 0) (.eq 2 0))))))
def fixedEqElem : Formula := (.all (.all (.all (.all (.imp (.eq 3 1) (.imp (.eq 2 0) (.imp (.mem 3 2) (.mem 1 0))))))))
variable {V : Type u} (mem : V → V → Prop)
end OpenTuring.Logic.Membership
end

-- OpenTuring/SetTheory/Axioms.lean
section
namespace OpenTuring.SetTheory.Axioms
open OpenTuring.Logic.Membership
def fixedExt : Formula := (.all (.all (.imp (.all (.imp (.mem 0 2) (.mem 0 1))) (.imp (.all (.imp (.mem 0 1) (.mem 0 2))) (.eq 1 0)))))
def fixedEmpty : Formula := (.ex (.all (.imp (.mem 0 1) (.bot))))
def fixedPair : Formula := (.all (.all (.ex (.all (.and (.imp (.mem 0 1) (.or (.eq 0 3) (.eq 0 2))) (.imp (.or (.eq 0 3) (.eq 0 2)) (.mem 0 1)))))))
def fixedUnion : Formula := (.all (.ex (.all (.and (.imp (.mem 0 1) (.ex (.and (.mem 0 3) (.mem 1 0)))) (.imp (.ex (.and (.mem 0 3) (.mem 1 0))) (.mem 0 1))))))
def fixedPower : Formula := (.all (.ex (.all (.and (.imp (.mem 0 1) (.all (.imp (.mem 0 1) (.mem 0 3)))) (.imp (.all (.imp (.mem 0 1) (.mem 0 3))) (.mem 0 1))))))
def fixedOmega : Formula := (.ex (.and (.and (.ex (.and (.all (.imp (.mem 0 1) (.bot))) (.mem 0 1))) (.all (.imp (.mem 0 1) (.ex (.and (.all (.and (.imp (.mem 0 1) (.or (.mem 0 2) (.eq 0 2))) (.imp (.or (.mem 0 2) (.eq 0 2)) (.mem 0 1)))) (.mem 0 2)))))) (.all (.imp (.and (.ex (.and (.all (.imp (.mem 0 1) (.bot))) (.mem 0 1))) (.all (.imp (.mem 0 1) (.ex (.and (.all (.and (.imp (.mem 0 1) (.or (.mem 0 2) (.eq 0 2))) (.imp (.or (.mem 0 2) (.eq 0 2)) (.mem 0 1)))) (.mem 0 2)))))) (.all (.imp (.mem 0 2) (.mem 0 1)))))))
def fixedFoundation : Formula := (.all (.imp (.ex (.mem 0 1)) (.ex (.and (.mem 0 1) (.all (.imp (.mem 0 1) (.imp (.mem 0 2) (.bot))))))))
def separationFormula (body : Formula) := Formula.all (.ex (.all
 (sourceIff (.mem 0 1) (.and (.mem 0 2) body))))
def functionalityFormula (a b : Formula) := Formula.all (.all (.all
 (.imp a (.imp b (.eq 1 0)))))
def replacementFormula (a b c : Formula) := Formula.imp (functionalityFormula a b)
 (.all (.ex (.all (sourceIff (.mem 0 1) (.ex (.and (.mem 0 3) c))))))
def sepIndex (i : Nat) := if i=0 then 0 else i+2
def repAIndex (i : Nat) := if i=0 then 2 else if i=1 then 1 else i+1
def repBIndex (i : Nat) := if i=0 then 2 else if i=1 then 0 else i+1
def repCIndex (i : Nat) := if i=0 then 0 else if i=1 then 1 else i+2
def separationSchema (n : Nat) (phi : Formula) := allPrefix n (separationFormula (rename sepIndex phi))
def replacementSchema (n : Nat) (phi : Formula) := allPrefix n
 (replacementFormula (rename repAIndex phi) (rename repBIndex phi) (rename repCIndex phi))
end OpenTuring.SetTheory.Axioms
end

-- OpenTuring/Theory/ZF/Axioms.lean
section
open OpenTuring.SetTheory.Axioms
open OpenTuring.Logic.Membership
universe u
namespace OpenTuring.Theory.ZF
open OpenTuring.Logic.Membership
def FixedAxiom (p:Formula):Prop:=
 p=fixedRefl ∨ p=fixedSym ∨ p=fixedTrans ∨ p=fixedEqElem ∨ p=fixedExt ∨
 p=fixedEmpty ∨ p=fixedPair ∨ p=fixedUnion ∨ p=fixedPower ∨ p=fixedOmega ∨ p=fixedFoundation
def Axiom (p:Formula):Prop:= FixedAxiom p ∨
 (∃ n body,Bound body (n+1) ∧ p=separationSchema n body) ∨
 (∃ n body,Bound body (n+2) ∧ p=replacementSchema n body)
end OpenTuring.Theory.ZF
end

-- OpenTuring/Logic/Membership/UncheckedSetFormula.lean
section
open OpenTuring.Logic.Membership
namespace OpenTuring.Logic.Membership
abbrev UncheckedSetFormula := Nat → Formula
namespace UncheckedSetFormula
def falsity : UncheckedSetFormula := fun _ => .bot
def eq (x y : Nat) : UncheckedSetFormula := fun d => .eq (d - (x + 1)) (d - (y + 1))
def mem (x y : Nat) : UncheckedSetFormula := fun d => .mem (d - (x + 1)) (d - (y + 1))
def both (p q : UncheckedSetFormula) : UncheckedSetFormula := fun d => .and (p d) (q d)
def either (p q : UncheckedSetFormula) : UncheckedSetFormula := fun d => .or (p d) (q d)
def implies (p q : UncheckedSetFormula) : UncheckedSetFormula := fun d => .imp (p d) (q d)
def neg (p : UncheckedSetFormula) : UncheckedSetFormula := implies p falsity
def iff (p q : UncheckedSetFormula) : UncheckedSetFormula := both (implies p q) (implies q p)
def every (body : Nat → UncheckedSetFormula) : UncheckedSetFormula := fun d => .all (body d (d + 1))
def someSet (body : Nat → UncheckedSetFormula) : UncheckedSetFormula := fun d => .ex (body d (d + 1))
def eachIn (domain : Nat) (body : Nat → UncheckedSetFormula) : UncheckedSetFormula :=
  every fun x => implies (mem x domain) (body x)
def someIn (domain : Nat) (body : Nat → UncheckedSetFormula) : UncheckedSetFormula :=
  someSet fun x => both (mem x domain) (body x)
def allOf : List UncheckedSetFormula → UncheckedSetFormula
  | [] => neg falsity
  | p :: ps => both p (allOf ps)
def anyOf : List UncheckedSetFormula → UncheckedSetFormula
  | [] => falsity
  | p :: ps => either p (anyOf ps)
def empty (a : Nat) : UncheckedSetFormula :=
  every fun x => neg (mem x a)
def subset (a b : Nat) : UncheckedSetFormula :=
  eachIn a fun x => mem x b
def successor (a b : Nat) : UncheckedSetFormula :=
  every fun x => iff (mem x b) (either (mem x a) (eq x a))
def numeral : Nat → Nat → UncheckedSetFormula
  | 0, a => empty a
  | n + 1, a => someSet fun b => both (numeral n b) (successor b a)
def unorderedPair (a b p : Nat) : UncheckedSetFormula :=
  every fun x => iff (mem x p) (either (eq x a) (eq x b))
def orderedPair (a b p : Nat) : UncheckedSetFormula :=
  someSet fun singleton => someSet fun double =>
    allOf [unorderedPair a a singleton, unorderedPair a b double, unorderedPair singleton double p]
def graphValue (graph x y : Nat) : UncheckedSetFormula :=
  someIn graph fun p => orderedPair x y p
def functionOn (graph domain : Nat) : UncheckedSetFormula :=
  both
    (eachIn graph fun p => someIn domain fun x => someSet fun y => orderedPair x y p)
    (eachIn domain fun x => someSet fun y =>
      both (graphValue graph x y) (every fun z => implies (graphValue graph x z) (eq z y)))
def functionInto (graph domain codomain : Nat) : UncheckedSetFormula :=
  both (functionOn graph domain)
    (eachIn domain fun x => every fun y => implies (graphValue graph x y) (mem y codomain))
def inductiveSet (a : Nat) : UncheckedSetFormula :=
  both (someIn a empty) (eachIn a fun x => someIn a (successor x))
def omegaSet (w : Nat) : UncheckedSetFormula :=
  both (inductiveSet w) (every fun a => implies (inductiveSet a) (subset w a))
def transitive (a : Nat) : UncheckedSetFormula :=
  eachIn a fun x => subset x a
def ordinal (a : Nat) : UncheckedSetFormula :=
  both (transitive a) (eachIn a transitive)
def hierarchy (graph domain : Nat) : UncheckedSetFormula :=
  both (functionOn graph domain)
    (eachIn domain fun b => every fun stage => implies (graphValue graph b stage)
      (every fun x => iff (mem x stage)
        (someIn b fun a => someSet fun earlier => both (graphValue graph a earlier) (subset x earlier))))
def rank (height stage : Nat) : UncheckedSetFormula :=
  both (ordinal height)
    (someSet fun domain => someSet fun graph =>
      allOf [successor height domain, hierarchy graph domain, graphValue graph height stage])
end UncheckedSetFormula
end OpenTuring.Logic.Membership
end

-- OpenTuring/SetTheory/Classes/CodedSatisfaction.lean
section
open OpenTuring.Logic.Membership
namespace OpenTuring.Logic.Membership.UncheckedSetFormula
def syntaxRow (rows i : Nat) (body : Nat → Nat → Nat → UncheckedSetFormula) : UncheckedSetFormula :=
  someSet fun row => someSet fun tag => someSet fun operands =>
    someSet fun first => someSet fun second =>
      allOf [graphValue rows i row, orderedPair tag operands row,
        orderedPair first second operands, body tag first second]
def validRow (arity i tag first second : Nat) : UncheckedSetFormula :=
  anyOf [
    allOf [numeral 0 tag, mem first arity, mem second arity],
    allOf [numeral 1 tag, mem first arity, mem second arity],
    both (numeral 2 tag) (mem first i),
    allOf [numeral 3 tag, mem first i, mem second i],
    allOf [numeral 4 tag, mem first arity, mem second i]
  ]
def syntaxCode (w arity count rows : Nat) : UncheckedSetFormula :=
  allOf [mem arity w, mem count w, neg (empty count), functionOn rows count,
    eachIn count fun i => syntaxRow rows i fun tag first second =>
      allOf [mem first w, mem second w, validRow arity i tag first second]]
def agreesAway (arity old new index : Nat) : UncheckedSetFormula :=
  eachIn arity fun i => implies (neg (eq i index))
    (every fun x => iff (graphValue old i x) (graphValue new i x))
def atomicTruth (relation : Nat → Nat → UncheckedSetFormula) (env first second : Nat) : UncheckedSetFormula :=
  someSet fun x => someSet fun y =>
    allOf [graphValue env first x, graphValue env second y, relation x y]
def rowTruth (arity stage sat env tag first second : Nat) : UncheckedSetFormula :=
  anyOf [
    both (numeral 0 tag) (atomicTruth eq env first second),
    both (numeral 1 tag) (atomicTruth mem env first second),
    both (numeral 2 tag) (neg (graphValue sat first env)),
    allOf [numeral 3 tag, graphValue sat first env, graphValue sat second env],
    both (numeral 4 tag)
      (someSet fun amended =>
        allOf [functionInto amended arity stage, agreesAway arity env amended first,
          graphValue sat second amended])
  ]
def truthSet (arity count rows stage sat : Nat) : UncheckedSetFormula :=
  eachIn count fun i => every fun env => implies (functionInto env arity stage)
    (syntaxRow rows i fun tag first second =>
      iff (graphValue sat i env) (rowTruth arity stage sat env tag first second))
def mappedAssignment (arity embedding source target : Nat) : UncheckedSetFormula :=
  eachIn arity fun i => every fun x => every fun y =>
    implies (both (graphValue source i x) (graphValue embedding x y)) (graphValue target i y)
def internallyElementaryOn (w stage embedding : Nat) : UncheckedSetFormula :=
  every fun arity => every fun count => every fun rows =>
    implies (syntaxCode w arity count rows)
      (someSet fun sat =>
        both (truthSet arity count rows stage sat)
          (eachIn count fun i => every fun source => every fun target =>
            implies (allOf [functionInto source arity stage, functionInto target arity stage,
                mappedAssignment arity embedding source target])
              (iff (graphValue sat i source) (graphValue sat i target))))
end OpenTuring.Logic.Membership.UncheckedSetFormula
end

-- OpenTuring/SetTheory/Arithmetic/Internal.lean
section
namespace OpenTuring.SetTheory.Arithmetic
section InternalSets
variable {V : Type u} (E : V → V → Prop)
def Empty (a : V) : Prop := ∀ x, ¬ E x a
def Succ (a b : V) : Prop := ∀ x, E x b ↔ E x a ∨ x = a
def Pair (a b p : V) : Prop := ∀ x, E x p ↔ x = a ∨ x = b
def OrderedPair (a b p : V) : Prop :=
 ∃ aa ab, Pair E a a aa ∧ Pair E a b ab ∧ Pair E aa ab p
def At (f x y : V) : Prop := ∃ p, E p f ∧ OrderedPair E x y p
def FunctionOn (f domain : V) : Prop :=
 (∀ x, E x domain → ∃ y, At E f x y ∧ ∀ z, At E f x z → z = y) ∧
 (∀ p, E p f → ∃ x y, E x domain ∧ OrderedPair E x y p)
def Inductive (a : V) : Prop :=
 (∃ z, Empty E z ∧ E z a) ∧ ∀ x, E x a → ∃ y, Succ E x y ∧ E y a
def Omega (w : V) : Prop :=
 Inductive E w ∧ ∀ a, Inductive E a → ∀ x, E x w → E x a
def NatObject (x : V) : Prop := ∃ w, Omega E w ∧ E x w
def Numeral : Nat → V → Prop
 | 0, x => Empty E x
 | n + 1, x => ∃ y, Numeral n y ∧ Succ E y x
def Add (a b c : V) : Prop :=
 NatObject E a ∧ NatObject E b ∧ NatObject E c ∧
 ∃ z domain f, Empty E z ∧ Succ E b domain ∧ FunctionOn E f domain ∧
 At E f z a ∧ At E f b c ∧
 (∀ i x, E i domain → At E f i x → NatObject E x) ∧
 ∀ i, E i b → ∃ j x y, Succ E i j ∧ At E f i x ∧ At E f j y ∧ Succ E x y
def Mul (a b c : V) : Prop :=
 NatObject E a ∧ NatObject E b ∧ NatObject E c ∧
 ∃ z domain f, Empty E z ∧ Succ E b domain ∧ FunctionOn E f domain ∧
 At E f z z ∧ At E f b c ∧
 (∀ i x, E i domain → At E f i x → NatObject E x) ∧
 ∀ i, E i b → ∃ j x y, Succ E i j ∧ At E f i x ∧ At E f j y ∧ Add E x a y
def BitCons (bit : Bool) (x y : V) : Prop :=
 ∃ b two twice, Numeral E (if bit then 1 else 0) b ∧ Numeral E 2 two ∧
 Mul E two x twice ∧ Add E b twice y
end InternalSets
end OpenTuring.SetTheory.Arithmetic
end

-- OpenTuring/Logic/History.lean
section
namespace OpenTuring.Logic.FirstOrder.Internal
section InternalSets
variable {V : Type u} (E : V → V → Prop)
open OpenTuring.SetTheory.Arithmetic
structure Configuration (V : Type u) where
  state : V
  left : V
  right : V
end InternalSets
end OpenTuring.Logic.FirstOrder.Internal
end

-- OpenTuring/Arithmetic/SigmaSyntax.lean
section
namespace OpenTuring.Logic.FirstOrder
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
abbrev ArithTerm.natValue (t : ArithTerm) (s : Nat → Nat) : Nat := t.value s
abbrev SigmaFormula.natEval (φ : SigmaFormula) (s : Nat → Nat) : Prop := φ.value s
end OpenTuring.Logic.FirstOrder
end

-- OpenTuring/SetTheory/Arithmetic/SigmaEvaluation.lean
section
open OpenTuring.Logic.Membership
namespace OpenTuring.Logic.FirstOrder
open OpenTuring.SetTheory.Arithmetic
def ArithTerm.graph {V:Type u} (E:V→V→Prop):ArithTerm→(Nat→V)→V→Prop
 | .zero,_,z=>Numeral E 0 z
 | .one,_,z=>Numeral E 1 z
 | .var i,s,z=>NatObject E z ∧ z=s i
 | .add p q,s,z=>∃a b,p.graph E s a ∧ q.graph E s b ∧ Add E a b z
 | .mul p q,s,z=>∃a b,p.graph E s a ∧ q.graph E s b ∧ Mul E a b z
def SigmaFormula.internalEval {V:Type u} (E:V→V→Prop):SigmaFormula→(Nat→V)→Prop
 | .atom p q eq pos,s=>∃a b,p.graph E s a ∧ q.graph E s b ∧
   (if pos then (if eq then a=b else E a b) else ¬(if eq then a=b else E a b))
 | .conj p q,s=>p.internalEval E s ∧ q.internalEval E s
 | .disj p q,s=>p.internalEval E s ∨ q.internalEval E s
 | .exists_ p,s=>∃x:V,NatObject E x ∧ p.internalEval E (OpenTuring.Logic.Membership.pushValue s x)
 | .forallLt b p,s=>∃bound,b.graph E s bound ∧
   ∀x:V,NatObject E x→E x bound→p.internalEval E (OpenTuring.Logic.Membership.pushValue s x)
end OpenTuring.Logic.FirstOrder
end

-- OpenTuring/Theory/Berkeley/Sentence.lean
section
open OpenTuring.Logic.Membership
namespace OpenTuring.Theory.Berkeley
open OpenTuring.Logic.Membership.UncheckedSetFormula
def bijection (graph domain range : Nat) : UncheckedSetFormula :=
  allOf [functionInto graph domain range,
    eachIn range fun y => someIn domain fun x => graphValue graph x y,
    eachIn domain fun x => eachIn domain fun y => every fun z =>
      implies (both (graphValue graph x z) (graphValue graph y z)) (eq x y)]
def initialOrdinal (delta : Nat) : UncheckedSetFormula :=
  both (ordinal delta)
    (eachIn delta fun alpha => every fun graph => neg (bijection graph alpha delta))
def criticalPoint (embedding kappa : Nat) : UncheckedSetFormula :=
  both (eachIn kappa fun alpha => graphValue embedding alpha alpha)
    (someSet fun image => both (graphValue embedding kappa image) (neg (eq kappa image)))
def berkeleyAt (omega delta : Nat) : UncheckedSetFormula :=
  allOf [omegaSet omega, initialOrdinal delta, subset omega delta,
    every fun domain => implies (both (transitive domain) (mem delta domain))
      (eachIn delta fun eta => someSet fun embedding => someIn delta fun kappa =>
        allOf [mem eta kappa, functionInto embedding domain domain,
          internallyElementaryOn omega domain embedding, criticalPoint embedding kappa])]
def berkeleyAxiom : Formula := (someSet fun omega => someSet fun delta => berkeleyAt omega delta) 0
end OpenTuring.Theory.Berkeley
end

-- OpenTuring/Theory/Berkeley/Extension.lean
section
namespace OpenTuring.Theory.Berkeley.Membership
def withBerkeley (base : OpenTuring.Logic.Membership.Theory) : OpenTuring.Logic.Membership.Theory :=
  OpenTuring.Logic.AxiomSet.adjoin base berkeleyAxiom
end OpenTuring.Theory.Berkeley.Membership
end

-- OpenTuring/Theory/Berkeley/ZF.lean
section
open OpenTuring.Logic.Membership
namespace OpenTuring.Theory.Berkeley
def zfBerkeley : OpenTuring.Logic.Membership.Theory := OpenTuring.Theory.Berkeley.Membership.withBerkeley OpenTuring.Theory.ZF.Axiom
end OpenTuring.Theory.Berkeley
end

-- OpenTuring/Machine/PartialRun.lean
section
namespace OpenTuring.PartialRun
variable {α : Type u} {β : Type v}
def advance (next : α → Option α) : α → Nat → Option α
  | start, 0 => some start
  | start, n + 1 => (next start).bind (fun state => advance next state n)
def Halts (next : α → Option α) (start : α) : Prop :=
  ∃ n finish, advance next start n = some finish ∧ next finish = none
end OpenTuring.PartialRun
end

-- OpenTuring/Machine/Packed/Format.lean
section
namespace OpenTuring.Machine.Packed
structure Row where
  next : Nat
  write : Bool
  right : Bool
  deriving DecidableEq, Repr
structure RowFormat where
  targetBits : Nat
  deriving DecidableEq, Repr
structure Table (format : RowFormat) where
  bits : Nat
  deriving DecidableEq, Repr
namespace RowFormat
abbrev standard : RowFormat := ⟨9⟩
abbrev width (f : RowFormat) := f.targetBits + 2
abbrev capacity (f : RowFormat) := @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat)) 2 f.targetBits
abbrev radix (f : RowFormat) := @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat)) 2 f.width
end RowFormat
def Table.lookup {format : RowFormat} (table : Table format) (index : Nat) : Nat :=
  (table.bits >>> (format.width * index)) % format.radix
namespace RowFormat
def decode (code : Nat) : Row :=
  ⟨code / 4, decide (code / 2 % 2 = 1), decide (code % 2 = 1)⟩
end RowFormat
end OpenTuring.Machine.Packed
end

-- OpenTuring/Machine/Packed.lean
section
open OpenTuring
namespace OpenTuring.Machine.Packed
structure Configuration where
  state : Nat
  left : Nat
  right : Nat
  deriving DecidableEq, Repr
def blank : Configuration := ⟨0, 0, 0⟩
structure Machine (format : RowFormat) where
  workingStates : Nat
  table : Table format
abbrev StandardMachine := Machine RowFormat.standard
def Machine.ofLiteral (format : RowFormat) (workingStates bits : Nat) : Machine format :=
  ⟨workingStates, ⟨bits⟩⟩
variable {format : RowFormat}
def Machine.rowCode (m : Machine format) (state : Fin m.workingStates) (read : Bool) : Nat :=
  m.table.lookup (2 * state.val + read.toNat)
def Machine.row? (m : Machine format) (state : Nat) (read : Bool) : Option Row :=
  if active : state < m.workingStates then
    some (RowFormat.decode (m.rowCode ⟨state, active⟩ read))
  else none
def step (m : Machine format) (c : Configuration) : Option Configuration :=
  if m.workingStates ≤ c.state then none else
    let row := m.table.lookup (2 * c.state + c.right % 2)
    let written := row / 2 % 2
    let next := row / 4
    let tail := c.right / 2
    if row % 2 = 1 then
      some ⟨next, 2 * c.left + written, tail⟩
    else
      some ⟨next, c.left / 2, 4 * tail + 2 * written + c.left % 2⟩
end OpenTuring.Machine.Packed
end

-- OpenTuring/Machine/Binary.lean
section
namespace OpenTuring.Machine.Binary
structure Action (Q : Type u) where
  write : Bool
  direction : Turing.Dir
  next : Q
  deriving DecidableEq
abbrev Transition (Q : Type u) := Q → Bool → Option (Action Q)
end OpenTuring.Machine.Binary
end

-- OpenTuring/Machine/Binary/StateEncoding.lean
section
namespace OpenTuring.Machine.Binary
structure StateEncoding (Q : Type) where
  states : List Q
  covers : ∀ q, q ∈ states
  code : Q ↪ Nat
end OpenTuring.Machine.Binary
end

-- OpenTuring/Machine/Packed/SymbolicTable.lean
section
namespace OpenTuring.Machine.Packed
variable {format : RowFormat}
def rowTargetCodes (m : Machine format) : List Nat :=
  (List.finRange m.workingStates).flatMap fun q =>
    [false, true].map fun read => (RowFormat.decode (m.rowCode q read)).next
def stateCodes (m : Machine format) (start : Nat) : List Nat :=
  (start :: List.range m.workingStates ++ rowTargetCodes m).eraseDups
abbrev StateLabel (m : Machine format) (start : Nat) := {q : Nat // q ∈ stateCodes m start}
theorem start_mem_stateCodes (m : Machine format) (start : Nat) :
    start ∈ stateCodes m start := by
  simp [stateCodes]
theorem row_target_mem_stateCodes (m : Machine format) {start q : Nat} {read : Bool} {row : Row}
    (found : m.row? q read = some row) : row.next ∈ stateCodes m start := by
  unfold Machine.row? at found
  split at found
  next active =>
    cases found
    have bit : read ∈ [false, true] := by cases read <;> decide
    have target : (RowFormat.decode (m.rowCode ⟨q, active⟩ read)).next ∈ rowTargetCodes m :=
      List.mem_flatMap.mpr ⟨⟨q, active⟩, List.mem_finRange _, List.mem_map.mpr ⟨read, bit, rfl⟩⟩
    simp [stateCodes, target]
  next => contradiction
def stateEncoding (m : Machine format) (start : Nat) : Binary.StateEncoding (StateLabel m start) :=
  ⟨(stateCodes m start).attach, List.mem_attach _, ⟨Subtype.val, Subtype.val_injective⟩⟩
def startLabel (m : Machine format) (start : Nat) : StateLabel m start :=
  ⟨start, start_mem_stateCodes m start⟩
def symbolicTable (m : Machine format) (start : Nat) : Binary.Transition (StateLabel m start) :=
  fun q read =>
    match found : m.row? q.val read with
    | none => none
    | some row =>
      some ⟨row.write, if row.right then .right else .left,
        ⟨row.next, row_target_mem_stateCodes m found⟩⟩
end OpenTuring.Machine.Packed
end

-- OpenTuring/Logic/SetGraphs.lean
section
open OpenTuring.Logic.Membership
namespace OpenTuring.Logic.Membership.UncheckedSetFormula
variable {V : Type u} {E : V → V → Prop} {d : Nat} {env : Nat → V} {default : V}
def natObject (a : Nat) : UncheckedSetFormula :=
  someSet fun w => both (omegaSet w) (mem a w)
end OpenTuring.Logic.Membership.UncheckedSetFormula
end

-- OpenTuring/Logic/Arithmetic.lean
section
open OpenTuring.Logic.Membership
namespace OpenTuring.Logic.Membership.UncheckedSetFormula
def addition (a b c : Nat) : UncheckedSetFormula :=
  allOf [natObject a, natObject b, natObject c,
    someSet fun origin => someSet fun domain => someSet fun history =>
      allOf [empty origin, successor b domain, functionOn history domain, graphValue history origin a,
        graphValue history b c,
        eachIn domain fun i => every fun x => implies (graphValue history i x) (natObject x),
        eachIn b fun i => someSet fun j => someSet fun x => someSet fun y =>
          allOf [successor i j, graphValue history i x, graphValue history j y, successor x y]]]
def multiplication (a b c : Nat) : UncheckedSetFormula :=
  allOf [natObject a, natObject b, natObject c,
    someSet fun origin => someSet fun domain => someSet fun history =>
      allOf [empty origin, successor b domain, functionOn history domain, graphValue history origin origin,
        graphValue history b c,
        eachIn domain fun i => every fun x => implies (graphValue history i x) (natObject x),
        eachIn b fun i => someSet fun j => someSet fun x => someSet fun y =>
          allOf [successor i j, graphValue history i x, graphValue history j y, addition x a y]]]
def bitCons (b : Bool) (x y : Nat) : UncheckedSetFormula :=
  someSet fun bit => someSet fun two => someSet fun twice =>
    allOf [numeral (if b then 1 else 0) bit, numeral 2 two,
      multiplication two x twice, addition bit twice y]
variable {V : Type u} {E : V → V → Prop} {d : Nat} {env : Nat → V} {default : V}
end OpenTuring.Logic.Membership.UncheckedSetFormula
end

-- OpenTuring/Logic/TapeFormulas.lean
section
open OpenTuring.Logic.Membership
namespace OpenTuring.Logic.Membership
namespace UncheckedSetFormula
abbrev Levels := OpenTuring.Logic.FirstOrder.Internal.Configuration Nat
def someConfig (body : Levels → UncheckedSetFormula) : UncheckedSetFormula :=
  someSet fun q => someSet fun l => someSet fun r => body ⟨q, l, r⟩
def leftMove (write head : Bool) (s t : Levels) (tail : Nat) : UncheckedSetFormula :=
  someSet fun left => someSet fun middle =>
    allOf [bitCons head left s.left, eq t.left left,
      bitCons write tail middle, bitCons head middle t.right]
def move (read write right : Bool) (next : Nat) (s t : Levels) : UncheckedSetFormula :=
  someSet fun tail =>
    allOf [bitCons read tail s.right, numeral next t.state,
      if right then both (bitCons write s.left t.left) (eq t.right tail)
      else either (leftMove write false s t tail) (leftMove write true s t tail)]
variable {V : Type u} {E : V → V → Prop} {d : Nat} {env : Nat → V} {default : V}
end UncheckedSetFormula
end OpenTuring.Logic.Membership
end

-- OpenTuring/Logic/BinaryHistoryFormula.lean
section
open OpenTuring.Logic.Membership
namespace OpenTuring.Logic.Membership.UncheckedSetFormula
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.Machine.Binary (Transition)
def successfulRow (source : Nat) (read write right : Bool) (next : Nat)
    (s t : Levels) : UncheckedSetFormula :=
  both (numeral source s.state) (move read write right next s t)
variable {Q : Type} (states : List Q) (code : Q ↪ Nat) (table : Transition Q)
def binaryStep (s t : Levels) : UncheckedSetFormula :=
  anyOf (states.map fun q => anyOf ([false, true].map fun read =>
    match table q read with
    | none => falsity
    | some a => successfulRow (code q) read a.write
        (match a.direction with | .right => true | .left => false) (code a.next) s t))
def atConfiguration (graphs : Levels) (time : Nat) (body : Levels → UncheckedSetFormula) : UncheckedSetFormula :=
  someConfig fun c => allOf [graphValue graphs.state time c.state,
    graphValue graphs.left time c.left, graphValue graphs.right time c.right, body c]
def binaryHistory (initial : Nat → Levels → UncheckedSetFormula) (terminal : Levels → UncheckedSetFormula) :
    UncheckedSetFormula :=
  someSet fun k => someSet fun dom => someSet fun z => someConfig fun graphs =>
    allOf [natObject k, successor k dom, empty z,
      functionOn graphs.state dom, functionOn graphs.left dom, functionOn graphs.right dom,
      atConfiguration graphs z (initial z),
      eachIn k fun i => someSet fun j => both (successor i j)
        (atConfiguration graphs i fun s =>
          atConfiguration graphs j fun t => binaryStep states code table s t),
      atConfiguration graphs k terminal]
end OpenTuring.Logic.Membership.UncheckedSetFormula
end

-- OpenTuring/Logic/BinaryHaltingFormula.lean
section
open OpenTuring.Logic.Membership
namespace OpenTuring.SetTheory.Arithmetic
open OpenTuring.Logic.FirstOrder
open OpenTuring.Machine.Binary (Transition)
variable {V : Type u} (E : V → V → Prop)
end OpenTuring.SetTheory.Arithmetic
namespace OpenTuring.Logic.Membership.UncheckedSetFormula
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.Machine.Binary (Transition StateEncoding)
variable {Q : Type} (states : List Q) (code : Q ↪ Nat) (table : Transition Q)
def blankStart (start z : Nat) (c : Levels) : UncheckedSetFormula :=
  allOf [if start = 0 then eq c.state z else numeral start c.state,
    eq c.left z, eq c.right z]
def missingRows : List (Q × Bool) :=
  (states.flatMap fun q => [false, true].map fun b => (q, b)).filter fun (q, b) =>
    (table q b).isNone
def missingRow (c : Levels) (arm : Q × Bool) : UncheckedSetFormula :=
  someSet fun tail => both (numeral (code arm.1) c.state) (bitCons arm.2 tail c.right)
def missingRowFormula (c : Levels) : UncheckedSetFormula :=
  anyOf ((missingRows states table).map (missingRow code c))
def binaryHalting (labels : StateEncoding Q) (table : Transition Q) (start : Q) : Formula :=
  binaryHistory labels.states labels.code table (blankStart (labels.code start))
    (missingRowFormula labels.states labels.code table) 0
end OpenTuring.Logic.Membership.UncheckedSetFormula
end

-- OpenTuring/Logic/PackedHaltingFormula.lean
section
open OpenTuring.Logic.Membership
namespace OpenTuring.Logic.Membership.UncheckedSetFormula
open OpenTuring.Machine.Packed
variable {format : RowFormat}
def packedHalting (m : Machine format) (start : Nat) : Formula :=
  binaryHalting (stateEncoding m start) (symbolicTable m start) (startLabel m start)
def packedBlankHalting (m : Machine format) : Formula := packedHalting m 0
end OpenTuring.Logic.Membership.UncheckedSetFormula
end

-- Berkeley_279/Machine/Literal.lean
section
namespace Berkeley_279.Machine
def packedLiteral : Nat := 0x9d3c07cd161cb4548451419b44c63d121f944466cd12174406f50f17d43867d0d20743085d0a19f0cc61d0921141c71c331b74186050506741081d021e94046dd001db33c274e419b38c6f4ff18518767c531813e46eced1df3dc67cfe1bb3f47e4fb0a70cc7d4f21f33e072c761853bc6dc611ef3d877cf51e93cc794531953c466cf01df3b861c611db3b064ceb18b3a819ce91873a070ce709d39864c531cb390604761c738819c61dc3380274d417b300274c019b3245e4df1bd30c6ecdc1b7368148d9165360604610a735c66cd619f3546143317f330604d416d34c29cd21a33402746119f1875c4ce09d18766cc219932c654c918732063cc618b31061cc21812e419cc11812fc5f4bd1792ec594ba09d2e45c4b716d2d45a4b31652c4584af15d2b42a4491592ac258aa0eb21c01c081532a0464a714d05b07ca5096290104a31451cc4f699113284015174f328019c1c00d85731e7b0c51b436c9f0952784ec3a1390ad29c9b1340ac050781332604bc960050d04ac941270dc494289230581067c12123c2fc8e0e523419c8c4d822c06c5f11503044e8810321c434294fd1013ee7050b0702565303d11d4248204f17f41c1a8c31844141e0c5204406180ff0a538c090df0953f27d4f99ec23e7a0f38a83883700f154122780e21dc3b414cad1b818c750611d035c380e70e038861cc112c0a05a8c006121e434e50a519e040b50b02cc710b11c01e06fc6f187374330db1b02746b0259a82ae530011041540208316c34c040d119c25c0a03d19832c640c70713146108d1801325fcbd0342ee5c0850fc2de5a8af0a71fc590868941ec5807915e294560ab95129c520210cc23e330a30c82844f09d11026c4c09611401e1e09591d24e4808f0bc16c460590a00d2450898b214e4345110806c410818fd12e3ec490f411c3c0418ec1d4390710dc1b4350690cc1940c0638c017c2e0350b400e2c4570a814e2844f89b12815c2909009c230450841041f03d8740e41b03482c0d019c3185f0b415c1505004c130250440840f41d0370640b0148270460700d01402603005006
def machine : OpenTuring.Machine.Packed.StandardMachine :=
  OpenTuring.Machine.Packed.Machine.ofLiteral .standard 279 packedLiteral
end Berkeley_279.Machine
end

-- Berkeley_279/Theory/Axiom.lean
section
namespace Berkeley_279.Theory
open OpenTuring.Logic.Membership
def Axiom : OpenTuring.Logic.Membership.Theory := OpenTuring.Theory.Berkeley.zfBerkeley
def Provable (p : Formula) : Prop := Axiom.Derives p
def Consistent : Prop := Axiom.Consistent
def Model {V : Type} (mem : V → V → Prop) : Prop := Axiom.AssignmentValid mem
end Berkeley_279.Theory
end

-- Berkeley_279/Theory/Soundness.lean
section
namespace Berkeley_279.Theory
open OpenTuring.Logic.Membership OpenTuring.Logic.FirstOrder
def RepresentsArithmetic (phi : SigmaFormula) (sentence : Formula) : Prop :=
  Closed sentence ∧ ∀ (V : Type) (E : V → V → Prop), Nonempty V → Model E →
    ∀ s env, (∀ i, OpenTuring.SetTheory.Arithmetic.NatObject E (env i)) →
      (eval E sentence s ↔ phi.internalEval E env)
def ArithmeticSigma1Sound : Prop :=
  ∀ phi, phi.bound 0 → ∀ sentence, RepresentsArithmetic phi sentence →
    Provable sentence → ∀ env, phi.natEval env
end Berkeley_279.Theory
end

-- Berkeley_279/Statement.lean
section
open OpenTuring.Logic.Membership
namespace Berkeley_279
open OpenTuring.Logic.FirstOrder
open OpenTuring.Machine.Packed
def haltingSentence : Formula := UncheckedSetFormula.packedBlankHalting Machine.machine
def MachineConsistencyGoal : Prop :=
  (¬OpenTuring.PartialRun.Halts (OpenTuring.Machine.Packed.step Machine.machine) blank) ↔ Theory.Consistent
def IndependenceChallenge : Prop :=
  (Theory.Consistent → ¬OpenTuring.PartialRun.Halts (OpenTuring.Machine.Packed.step Machine.machine) blank ∧
    ¬Theory.Provable (Neg haltingSentence)) ∧
  (Theory.ArithmeticSigma1Sound → ¬Theory.Provable haltingSentence ∧
    ¬Theory.Provable (Neg haltingSentence))
end Berkeley_279
end

namespace Berkeley_279

open OpenTuring.Machine.Packed

theorem nonhalting_iff_consistency :
    (¬OpenTuring.PartialRun.Halts (OpenTuring.Machine.Packed.step Machine.machine) blank) ↔ Theory.Consistent := by
  sorry

theorem exactClaim : IndependenceChallenge := by
  sorry

end Berkeley_279
