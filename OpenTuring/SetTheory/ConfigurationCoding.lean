module

public import OpenTuring.Logic.History

@[expose] public section
namespace OpenTuring.SetTheory.Arithmetic
section InternalSets
variable {V : Type u} (E : V → V → Prop)
open OpenTuring.Logic.FirstOrder.Internal (Configuration)
open OpenTuring.SetTheory.Arithmetic

/-- The three components are natural objects of the chosen membership structure. -/
def Valid (s : Configuration V) : Prop :=
  NatObject E s.state ∧ NatObject E s.left ∧ NatObject E s.right

/-- Cantor graph, matching the production equation
2*z=(a+b)*(a+b+1)+2*b. All witnesses are model objects. -/
def Cantor (a b z : V) : Prop :=
 NatObject E a ∧ NatObject E b ∧ NatObject E z ∧
 ∃ two sum next product twiceB twiceZ total,
 Numeral E 2 two ∧ Add E a b sum ∧ Succ E sum next ∧
 Mul E sum next product ∧ Mul E two b twiceB ∧
 Mul E two z twiceZ ∧ Add E product twiceB total ∧ twiceZ = total
def ListCons (a b c : V) : Prop := ∃ p, Cantor E a b p ∧ Succ E p c
def ListHead (x a : V) : Prop :=
 (Empty E x ∧ Empty E a) ∨ ∃ b, ListCons E a b x
def ListTail (x b : V) : Prop :=
 (Empty E x ∧ Empty E b) ∨ ∃ a, ListCons E a b x
def NumericConfCode (s : Configuration V) (code : V) : Prop :=
 ∃ lr, Cantor E s.left s.right lr ∧ Cantor E s.state lr code
end InternalSets
end OpenTuring.SetTheory.Arithmetic
