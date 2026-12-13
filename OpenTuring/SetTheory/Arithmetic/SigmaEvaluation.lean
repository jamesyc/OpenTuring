module
public import OpenTuring.Arithmetic.SigmaSyntax
public import OpenTuring.Logic.Membership
public import OpenTuring.SetTheory.Arithmetic.Internal

open OpenTuring.Logic.Membership

/-! Relational evaluation of arithmetic syntax in an arbitrary membership structure. -/
@[expose] public section
namespace OpenTuring.Arithmetic.Syntax

open OpenTuring.SetTheory.Arithmetic
/-- Fully relational evaluation, including arithmetic internal to a set model. -/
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
end OpenTuring.Arithmetic.Syntax
