module
public import Berkeley_279.Statement

/-!
# B279 statement definitions

This maintained snapshot uses OpenTuring namespaces and retains the mathematical
hypothesis predicates. `scripts/check_published_statement.py --check` checks its
fingerprint and the shared declaration projections against the rename baseline.
The corresponding equality and transport proofs are in
`Berkeley_279.PublishedStatementEquivalence`.
-/

@[expose] public section
namespace Berkeley_279.Published

open OpenTuring.Logic.Membership OpenTuring.Logic.FirstOrder

-- OpenTuring/Logic/Membership.lean
section
namespace Membership
universe u
abbrev Theory := Formula → Prop
namespace Theory
def Derives (T : Theory) (p : Formula) : Prop :=
  ∃ Γ : Context, (∀ q ∈ Γ, T q) ∧ ND (.seq Γ p)
def Consistent (T : Theory) : Prop := ¬T.Derives .bot
end Theory
end Membership
end

-- OpenTuring/Logic/Membership/TheorySemantics.lean
section
namespace Membership
variable {V : Type u} (mem : V → V → Prop)
def Theory.Models (T : Theory) (E : V → V → Prop) : Prop :=
  ∀ p, T p → ∀ s : Nat → V, eval E p s
end Membership
end

-- OpenTuring/Logic/Membership/Extensions.lean
section
namespace Membership.Theory
def extend (base extra : Theory) : Theory := fun p => base p ∨ extra p
end Membership.Theory
end

-- OpenTuring/Theory/ZF/Axioms.lean
section
open OpenTuring.Logic.Membership
universe u
namespace ZF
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
def FixedAxiom (p:Formula):Prop:=
 p=fixedRefl ∨ p=fixedSym ∨ p=fixedTrans ∨ p=fixedEqElem ∨ p=fixedExt ∨
 p=fixedEmpty ∨ p=fixedPair ∨ p=fixedUnion ∨ p=fixedPower ∨ p=fixedOmega ∨ p=fixedFoundation
def Axiom (p:Formula):Prop:= FixedAxiom p ∨
 (∃ n body,Bound body (n+1) ∧ p=separationSchema n body) ∨
 (∃ n body,Bound body (n+2) ∧ p=replacementSchema n body)
end ZF
end

-- OpenTuring/Logic/Membership/ArithmeticSoundness.lean
section
namespace Membership
structure ArithmeticReading (S : Type) where
  closed : S → Prop
  standard : S → (Nat → Nat) → Prop
  internal : S → {V : Type} → (V → V → Prop) → (Nat → V) → Prop
namespace ArithmeticReading
variable {S : Type} (R : ArithmeticReading S) (T : Theory)
def Represents (φ : S) (ψ : Formula) : Prop :=
  Closed ψ ∧ ∀ (V : Type) (E : V → V → Prop), Nonempty V → T.Models E →
    ∀ s env, (∀ i, OpenTuring.SetTheory.Arithmetic.NatObject E (env i)) →
      (eval E ψ s ↔ R.internal φ E env)
def Sound : Prop := ∀ φ, R.closed φ → ∀ ψ, R.Represents T φ ψ →
  T.Derives ψ → ∀ s, R.standard φ s
end ArithmeticReading
end Membership
end

-- OpenTuring/Logic/Membership/SigmaReading.lean
section
open OpenTuring.Logic.Membership
namespace FirstOrder
def sigmaReading : Membership.ArithmeticReading SigmaFormula where
  closed p := p.bound 0
  standard := SigmaFormula.value (V := Nat)
  internal := fun p => p.internalEval
end FirstOrder
end

-- OpenTuring/Theory/Berkeley/Sentence.lean
section
open OpenTuring.Logic.Membership
namespace Berkeley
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
end Berkeley
end

-- OpenTuring/Theory/Berkeley/Extension.lean
section
namespace Berkeley
def withBerkeley (base : Membership.Theory) : Membership.Theory :=
  base.extend (· = berkeleyAxiom)
end Berkeley
end

-- OpenTuring/Theory/Berkeley/ZF.lean
section
open OpenTuring.Logic.Membership
namespace Berkeley
def zfBerkeley : Membership.Theory := withBerkeley ZF.Axiom
end Berkeley
end

-- OpenTuring/Machine/Packed.lean
section
open OpenTuring
namespace Packed
open OpenTuring.Machine.Packed
variable {format : RowFormat}
def run (m : Machine format) : Nat → Configuration → Option Configuration
  | 0, c => some c
  | n + 1, c => match step m c with
    | some next => run m n next
    | none => none
end Packed
end

-- OpenTuring/Machine/Packed/Simulation.lean
section
open OpenTuring
namespace Packed
open OpenTuring.Machine.Packed
variable {format : RowFormat}
def HaltsFrom (m : Machine format) (c : Configuration) : Prop :=
  ∃ n terminal, run m n c = some terminal ∧ step m terminal = none
namespace RunSimulation
variable {State : Type} {next : State → Option State} {m : Machine format}
variable {frame : State → Configuration → Prop}
end RunSimulation
end Packed
end

-- Berkeley_279/Machine/Literal.lean
section
namespace Machine
def machine : OpenTuring.Machine.Packed.StandardMachine :=
  OpenTuring.Machine.Packed.Machine.ofLiteral .standard 279 Berkeley_279.Machine.packedLiteral
end Machine
end

-- Berkeley_279/Theory/Axiom.lean
section
namespace Theory
open OpenTuring.Logic.Membership
def Axiom : Membership.Theory := Berkeley.zfBerkeley
def Provable (p : Formula) : Prop := Axiom.Derives p
def Consistent : Prop := Axiom.Consistent
def Model {V : Type} (mem : V → V → Prop) : Prop := Axiom.Models mem
end Theory
end

-- Berkeley_279/Theory/Soundness.lean
section
namespace Theory
open OpenTuring.Logic.Membership OpenTuring.Logic.FirstOrder
def RepresentsArithmetic (phi : SigmaFormula) (sentence : Formula) : Prop :=
  FirstOrder.sigmaReading.Represents Axiom phi sentence
def ArithmeticSigma1Sound : Prop := FirstOrder.sigmaReading.Sound Axiom
end Theory
end

-- Berkeley_279/Statement.lean
section
open OpenTuring.Logic.Membership
namespace Statement
open OpenTuring.Logic.FirstOrder
open OpenTuring.Machine.Packed Packed
def haltingSentence : Formula := UncheckedSetFormula.packedBlankHalting Machine.machine
def MachineConsistencyGoal : Prop :=
  (¬HaltsFrom Machine.machine blank) ↔ Theory.Consistent
def IndependenceChallenge : Prop :=
  (Theory.Consistent → ¬HaltsFrom Machine.machine blank ∧
    ¬Theory.Provable (Neg haltingSentence)) ∧
  (Theory.ArithmeticSigma1Sound → ¬Theory.Provable haltingSentence ∧
    ¬Theory.Provable (Neg haltingSentence))
end Statement
end

end Berkeley_279.Published
