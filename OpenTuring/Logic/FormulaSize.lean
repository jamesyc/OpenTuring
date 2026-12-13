module
public import OpenTuring.Logic.Membership.UncheckedSetFormula

open OpenTuring.Logic.Membership

/-! Syntax-tree size counts one node per constructor, independently of index
sizes, host object sharing, and the serialization chosen by a caller. -/
@[expose] public section
namespace OpenTuring.Logic.Membership.Formula

def nodes : Formula → Nat
  | .bot | .mem .. | .eq .. => 1
  | .and p q | .or p q | .imp p q => p.nodes + q.nodes + 1
  | .all p | .ex p => p.nodes + 1

end OpenTuring.Logic.Membership.Formula

namespace OpenTuring.Logic.Membership.UncheckedSetFormula
open OpenTuring.Logic.Membership.Formula (nodes)

theorem nodes_numeral (n a d : Nat) : nodes (numeral n a d) = 14 * n + 4 := by
  induction n generalizing a d with
  | zero => rfl
  | succ n ih =>
    simp only [numeral, someSet, both, successor, every, iff, implies, either, mem, eq, nodes, ih]
    omega

/-- Exact contribution of one source numeral for each dense state in `[0, n)`.
A table emitting both rows separately pays this contribution twice. -/
theorem dense_numeral_nodes (n a d : Nat) :
    ((List.range n).map (fun q => nodes (numeral q a d))).sum = 7 * n * (n - 1) + 4 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
      nodes_numeral, Nat.add_one_sub_one]
    cases n <;> simp [Nat.mul_succ, Nat.succ_mul] <;> omega

end OpenTuring.Logic.Membership.UncheckedSetFormula
