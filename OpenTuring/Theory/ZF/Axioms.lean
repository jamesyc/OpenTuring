module
public import OpenTuring.SetTheory.Axioms

open OpenTuring.SetTheory.Axioms

open OpenTuring.Logic.Membership

/-! Fixed axioms and schemas of ordinary first-order ZF. -/

@[expose] public section
universe u

namespace OpenTuring.Theory.ZF

open OpenTuring.Logic.Membership

/-- All fixed axioms, including logical equality, omega, and foundation. -/
def FixedAxiom (p:Formula):Prop:=
 p=fixedRefl ∨ p=fixedSym ∨ p=fixedTrans ∨ p=fixedEqElem ∨ p=fixedExt ∨
 p=fixedEmpty ∨ p=fixedPair ∨ p=fixedUnion ∨ p=fixedPower ∨ p=fixedOmega ∨ p=fixedFoundation
/-- Full standard schemas, with arbitrary finite parameter lists. -/
def Axiom (p:Formula):Prop:= FixedAxiom p ∨
 (∃ n body,Bound body (n+1) ∧ p=separationSchema n body) ∨
 (∃ n body,Bound body (n+2) ∧ p=replacementSchema n body)
/-- A finite list of ZF axioms derives the formula in classical first-order logic. -/
def Provable (p : Formula) : Prop := OpenTuring.Logic.Membership.Theory.Derives Axiom p
/-- The ZF axioms do not derive falsity. -/
def Consistent : Prop := OpenTuring.Logic.Membership.Theory.Consistent Axiom
/-- Nonemptiness is separately required at every quantified model use. -/
def Model {V : Type u} (E : V → V → Prop) : Prop :=
  OpenTuring.Logic.Membership.Theory.AssignmentValid Axiom E

end OpenTuring.Theory.ZF
