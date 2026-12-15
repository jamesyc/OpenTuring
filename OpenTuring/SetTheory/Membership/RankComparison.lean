module
public import OpenTuring.SetTheory.Membership.RelationGraph

/-! The least represented predecessor-matching relation. Its definition is
about internal graph objects, not external ordinal ranks. -/
@[expose] public section
namespace OpenTuring.SetTheory.Membership
open OpenTuring.SetTheory.Arithmetic
variable {V : Type u}

def RankRule (relation comparison : V → V → Prop) (x y : V) : Prop :=
  ∀a, relation a x → ∃b, relation b y ∧ comparison a b

def RankClosed (E relation : V → V → Prop) (graph : V) : Prop :=
  ∀x y, RankRule relation (At E graph) x y → At E graph x y

def RankLe (E relation : V → V → Prop) (x y : V) : Prop :=
  ∀graph, RankClosed E relation graph → At E graph x y

def RankLt (E relation : V → V → Prop) (x y : V) : Prop :=
  ∃a, relation a y ∧ RankLe E relation x a

theorem RankLe.grow {E relation : V → V → Prop} {x y : V}
    (matching : RankRule relation (RankLe E relation) x y) : RankLe E relation x y := by
  intro graph closed
  apply closed x y
  intro a edge
  obtain ⟨b,target,rank⟩ := matching a edge
  exact ⟨b,target,rank graph closed⟩

end OpenTuring.SetTheory.Membership
