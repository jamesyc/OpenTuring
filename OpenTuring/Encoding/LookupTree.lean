module

public import Std

/-! Total finite lookup trees.

At a branch the low bit selects a child, and the remaining bits index that
child. A leaf supplies its value for every remaining index. This representation
lets kernel reduction visit only the selected path in a generated finite table.
It has no machine-specific size, element type, or padding convention.
-/

@[expose] public section
namespace OpenTuring.Encoding

inductive LookupTree (α : Type u) where
  | leaf (value : α)
  | branch (even odd : LookupTree α)

namespace LookupTree

def get (table : LookupTree α) (index : Nat) : α :=
  match table with
  | .leaf value => value
  | .branch even odd =>
      if index % 2 = 0 then even.get (index / 2) else odd.get (index / 2)

def All (predicate : α → Prop) : LookupTree α → Prop
  | .leaf value => predicate value
  | .branch even odd => All predicate even ∧ All predicate odd

theorem all_get {predicate : α → Prop} {table : LookupTree α}
    (checked : table.All predicate) (index : Nat) : predicate (table.get index) := by
  induction table generalizing index with
  | leaf value => exact checked
  | branch even odd evenIH oddIH =>
      simp only [get]
      split
      · exact evenIH checked.1 _
      · exact oddIH checked.2 _

def map (f : α → β) : LookupTree α → LookupTree β
  | .leaf value => .leaf (f value)
  | .branch even odd => .branch (even.map f) (odd.map f)

theorem get_map (table : LookupTree α) (f : α → β) (index : Nat) :
    (table.map f).get index = f (table.get index) := by
  induction table generalizing index with
  | leaf value => rfl
  | branch even odd evenIH oddIH =>
      simp only [map, get]
      split
      · exact evenIH _
      · exact oddIH _

end LookupTree
end OpenTuring.Encoding
