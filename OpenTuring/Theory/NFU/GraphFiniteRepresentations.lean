module

public import OpenTuring.Theory.NFU.GraphExtension
public import OpenTuring.Theory.NFU.GraphArithmetic
public import OpenTuring.SetTheory.Membership.AdjunctionFamily

/-! Graph representations whose vertex sets belong to an actual witness of
adjunction Infinity. This uses internal finiteness through that represented
family, never external finiteness of the carrier or of a chosen graph.
-/
@[expose] public section
namespace OpenTuring.Theory.NFU.SetModel
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Membership
open NF (Definable)
variable {V : Type u} {S : V → Prop} {E : V → V → Prop} [Nonempty V]
variable (model : SetModel S E)

def HasGraphInFamily (family x : V) : Prop :=
  ∃ relation root vertices, InternallyWellFounded E (At E relation) ∧ E vertices family ∧
    E root vertices ∧ GraphSupported E relation vertices ∧ model.graphType relation root = x

theorem hasGraphInFamily_defined (family : V) {n : Nat} (types : Fin n → Int) (x : Fin n) :
    Definable E types (fun args => model.HasGraphInFamily family (args x)) := by
  let inner : Fin (n+3) → Int := Fin.cases (types x - 5)
    (Fin.cases (types x - 6) (Fin.cases (types x - 3) types))
  let root : Fin (n+3) := (0 : Fin (n+2)).succ
  let relation : Fin (n+3) := (0 : Fin (n+1)).succ.succ
  have founded : Definable E inner
      (fun args => InternallyWellFounded E (At E (args relation))) :=
    Definable.internallyWellFounded relation
  have finite : Definable E inner (fun args => E (args 0) family) := Definable.mem_parameter 0 family
  have includes : Definable E inner (fun args => E (args root) (args 0)) :=
    Definable.mem root 0 (by change (types x - 6) + 1 = types x - 5; omega)
  have supported : Definable E inner (fun args => GraphSupported E (args relation) (args 0)) :=
    Definable.graphSupported relation 0 (by change types x - 3 = (types x - 5) + 2; omega)
  have value : Definable E inner
      (fun args => model.graphType (args relation) (args root) = args x.succ.succ.succ) :=
    model.graphType_defined relation root x.succ.succ.succ
      (by change types x - 3 = (types x - 6) + 3; omega)
      (by change types x = (types x - 6) + 6; omega)
  exact (founded.and (finite.and (includes.and (supported.and value)))).ex_first.ex_first.ex_first

theorem hasGraphInFamily_type {family x : V} (represented : model.HasGraphInFamily family x) :
    model.IsGraphType x := by
  obtain ⟨relation, root, _, founded, _, _, _, same⟩ := represented
  exact ⟨relation, root, founded, same⟩

theorem empty_graph_founded : InternallyWellFounded E (At E model.empty) :=
  (InternallyWellFounded.empty E).subrelation
    (fun _ _ ⟨p, member, _⟩ => model.empty_spec p member)

theorem graph_zero_represented {family : V} (closed : AdjunctionFamily E family) :
    ∃ zero, model.GraphZero zero ∧ model.HasGraphInFamily family zero := by
  let root := model.empty
  let vertices := model.singleton root
  have oneVertex : E vertices family := closed.adjoin model.empty root vertices
    (closed.empty model.empty model.empty_spec) (fun x =>
      (model.mem_singleton x root).trans
        ⟨fun same => .inr same, fun h => h.elim (fun member => (model.empty_spec x member).elim) id⟩)
  have vertex : E root vertices := (model.mem_singleton root root).mpr rfl
  have supported : GraphSupported E model.empty vertices := by
    rintro x y ⟨p, member, _⟩
    exact (model.empty_spec p member).elim
  let zero := model.graphType model.empty root
  have typeZero : model.IsGraphType zero := ⟨model.empty, root, model.empty_graph_founded, rfl⟩
  have empty : Empty model.GraphMembership zero := by
    intro y member
    obtain ⟨x, ⟨p, member, _⟩, _⟩ :=
      (model.graphMembership_iff model.empty_graph_founded root y).mp member
    exact model.empty_spec p member
  exact ⟨zero, ⟨typeZero, empty⟩, model.empty, root, vertices,
    model.empty_graph_founded, oneVertex, vertex, supported, rfl⟩

theorem graph_successor_represented {family x : V} (closed : AdjunctionFamily E family)
    (represented : model.HasGraphInFamily family x) :
    ∃ y, model.GraphSuccessor x y ∧ model.HasGraphInFamily family y := by
  obtain ⟨relation, root, vertices, founded, finite, rootMember, supported, rfl⟩ := represented
  obtain ⟨fresh, unused⟩ := closed.fresh finite
  obtain ⟨enlarged, _, extension⟩ := model.set_exists (t := 0)
    (P := fun x => E x vertices ∨ x = fresh)
    ((Definable.mem_parameter 0 vertices).or (Definable.eq_parameter 0 fresh))
  have finiteEnlarged := closed.adjoin vertices fresh enlarged finite extension
  obtain ⟨other, otherFounded, otherSupported, _, successor⟩ :=
    model.graph_extend_root founded supported rootMember unused extension
  exact ⟨model.graphType other fresh,
    ⟨⟨relation, root, founded, rfl⟩, ⟨other, fresh, otherFounded, rfl⟩, successor⟩,
    other, fresh, enlarged, otherFounded, finiteEnlarged,
    (extension fresh).mpr (.inr rfl), otherSupported, rfl⟩

theorem hasGraphInFamily_successor {family x y : V} (closed : AdjunctionFamily E family)
    (represented : model.HasGraphInFamily family x) (successor : model.GraphSuccessor x y) :
    model.HasGraphInFamily family y := by
  obtain ⟨other, step, otherRepresented⟩ := model.graph_successor_represented closed represented
  exact model.graphSuccessor_unique step successor ▸ otherRepresented

end OpenTuring.Theory.NFU.SetModel
