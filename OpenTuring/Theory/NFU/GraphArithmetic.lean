module

public import OpenTuring.Theory.NFU.GraphRaising
public import OpenTuring.SetTheory.Membership.FiniteOperations

/-! Zero and successor relations on graph types. These relations are
homogeneous, although type raising itself raises levels by six. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.SetModel
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Membership
open NF (Definable)
variable {V : Type u} {S : V → Prop} {E : V → V → Prop} [Nonempty V]
variable (model : SetModel S E)

def GraphZero (x : V) : Prop := model.IsGraphType x ∧ Empty model.GraphMembership x

def GraphSuccessor (x y : V) : Prop := model.IsGraphType x ∧ model.IsGraphType y ∧
  Adjoin model.GraphMembership x x y

theorem graphZero_defined {n : Nat} (types : Fin n → Int) (x : Fin n) :
    Definable E types (fun args => model.GraphZero (args x)) := by
  let inner : Fin (n+1) → Int := Fin.cases (types x) types
  have member : Definable E inner (fun args => model.GraphMembership (args 0) (args x.succ)) :=
    model.graphMembership_defined 0 x.succ rfl
  exact (model.isGraphType_defined types x).and member.not.all_first

theorem graphSuccessor_defined {n : Nat} {types : Fin n → Int} (x y : Fin n)
    (same : types x = types y) :
    Definable E types (fun args => model.GraphSuccessor (args x) (args y)) := by
  let inner : Fin (n+1) → Int := Fin.cases (types x) types
  have old : Definable E inner (fun args => model.GraphMembership (args 0) (args x.succ)) :=
    model.graphMembership_defined 0 x.succ rfl
  have added : Definable E inner (fun args => args 0 = args x.succ) := Definable.eq 0 x.succ rfl
  have new : Definable E inner (fun args => model.GraphMembership (args 0) (args y.succ)) :=
    model.graphMembership_defined 0 y.succ same
  exact (model.isGraphType_defined types x).and
    ((model.isGraphType_defined types y).and (new.iff (old.or added)).all_first)

theorem graphZero_unique {x y : V} (first : model.GraphZero x) (second : model.GraphZero y) : x = y :=
  model.graphMembership_extensional first.1 second.1
    (fun z => ⟨fun member => (first.2 z member).elim, fun member => (second.2 z member).elim⟩)

theorem graphSuccessor_unique {x y z : V} (first : model.GraphSuccessor x y)
    (second : model.GraphSuccessor x z) : y = z :=
  model.graphMembership_extensional first.2.1 second.2.1
    (fun w => (first.2.2 w).trans (second.2.2 w).symm)

theorem graphRaise_zero {x : V} (zero : model.GraphZero x) : model.GraphZero (model.graphRaise x) := by
  refine ⟨model.graphRaise_isGraphType x, ?_⟩
  intro y member
  obtain ⟨z, edge, _⟩ := (model.graphRaise_members x y).mp member
  exact zero.2 z edge

theorem graphZero_fixed {x : V} (zero : model.GraphZero x) : model.graphRaise x = x :=
  model.graphZero_unique (model.graphRaise_zero zero) zero

theorem graphRaise_successor {x y : V} (successor : model.GraphSuccessor x y) :
    model.GraphSuccessor (model.graphRaise x) (model.graphRaise y) := by
  refine ⟨model.graphRaise_isGraphType x, model.graphRaise_isGraphType y, ?_⟩
  intro z
  rw [model.graphRaise_members]
  constructor
  · rintro ⟨w, member, same⟩
    rcases (successor.2.2 w).mp member with old | equal
    · exact .inl ((model.graphRaise_members x z).mpr ⟨w, old, same⟩)
    · exact .inr (same.symm.trans (congrArg model.graphRaise equal))
  · rintro (old | same)
    · obtain ⟨w, member, equal⟩ := (model.graphRaise_members x z).mp old
      exact ⟨w, (successor.2.2 w).mpr (.inl member), equal⟩
    · exact ⟨x, (successor.2.2 x).mpr (.inr rfl), same.symm⟩

end OpenTuring.Theory.NFU.SetModel
