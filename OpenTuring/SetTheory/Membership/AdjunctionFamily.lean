module

public import OpenTuring.SetTheory.Membership.Infinity

/-! Named access to a witness of adjunction Infinity. These are exactly the
three clauses in `AdjunctionInfinity`, with no additional closure or choice
assumptions. -/
@[expose] public section
namespace OpenTuring.SetTheory.Membership
open OpenTuring.SetTheory.Arithmetic
variable {V : Type u} {E : V → V → Prop}

structure AdjunctionFamily (E : V → V → Prop) (family : V) : Prop where
  empty : ∀ a, Empty E a → E a family
  adjoin : ∀ a x result, E a family → Adjoin E a x result → E result family
  proper : ∀ universalSet, (∀ x, E x universalSet) → ¬E universalSet family

theorem AdjunctionInfinity.family (infinity : AdjunctionInfinity E) :
    ∃ family, AdjunctionFamily E family := by
  obtain ⟨family, empty, adjoin, proper⟩ := infinity
  exact ⟨family, empty, adjoin, proper⟩

theorem AdjunctionFamily.fresh {family source : V} (closed : AdjunctionFamily E family)
    (member : E source family) : ∃ x, ¬E x source := by
  classical
  apply Classical.byContradiction
  intro none
  apply closed.proper source (fun x => ?_) member
  apply Classical.byContradiction
  intro missing
  exact none ⟨x, missing⟩

end OpenTuring.SetTheory.Membership
