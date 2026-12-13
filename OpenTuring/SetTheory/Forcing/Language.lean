module
public import OpenTuring.Logic.ExpandedFragment
public import OpenTuring.Logic.ExpandedSubstitution

/-! A syntax and semantic interface for forcing translation. It assumes no set
operations, schemas, Choice principle, or particular construction of conditions. -/
open OpenTuring.Logic.Membership
@[expose] public section

namespace OpenTuring.SetTheory.Forcing

open OpenTuring.Logic.FirstOrder.Expanded

/-- The relations used by the recursive forcing clauses. -/
structure Semantics (V : Type u) where
  mem : V → V → Prop
  refines : V → V → Prop
  edge : V → V → V → Prop

/-- Evaluate the forcing clauses for any supplied semantic relations. -/
def Semantics.Forces {V : Type u} (S : Semantics V) : Fragment V → V → (Nat → V) → Prop
  | .bot, _, _ => False
  | .eq a b, _, s => a.value id s = b.value id s
  | .mem a b, _, s => S.mem (a.value id s) (b.value id s)
  | .order a b, p, s => S.edge p (a.value id s) (b.value id s)
  | .and a b, p, s => S.Forces a p s ∧ S.Forces b p s
  | .neg a, p, s => ∀ q, S.refines q p → ¬S.Forces a q s
  | .ex a, p, s => ∀ q, S.refines q p → ∃ r, S.refines r q ∧ ∃ x, S.Forces a r (pushValue s x)

/-- The templates are expanded formulas with names interpreted by identity.
Their meaning is required only when the extra predicate is empty. -/
structure Language {V : Type u} (S : Semantics V) where
  refines : Formula V
  refines_scope : Bound refines 2
  refines_eval : ∀ env, eval S.mem (fun _ _ => False) id refines env ↔ S.refines (env 0) (env 1)
  edge : Formula V
  edge_scope : Bound edge 3
  edge_eval : ∀ env, eval S.mem (fun _ _ => False) id edge env ↔ S.edge (env 0) (env 1) (env 2)

end OpenTuring.SetTheory.Forcing
