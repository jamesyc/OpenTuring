module
public import OpenTuring.SetTheory.Arithmetic.Internal

@[expose] public section

namespace OpenTuring.Logic.FirstOrder.Internal

/-! A run is a function graph indexed by the model's finite ordinals. -/

section InternalSets
variable {V : Type u} (E : V → V → Prop)
open OpenTuring.SetTheory.Arithmetic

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
end OpenTuring.Logic.FirstOrder.Internal
