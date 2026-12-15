module
public import OpenTuring.Theory.NFU.GraphRanks

/-! Every represented nonempty collection of graph types has a least rank.
The minimum is obtained from internal well-foundedness of the represented
upward closure, not from a choice of external ordinal ranks. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.SetModel
open OpenTuring.SetTheory.Membership
open NF (Definable)
variable {V : Type u} {S : V → Prop} {E : V → V → Prop} [Nonempty V]
variable (model : SetModel S E)

theorem graphRank_minimum (source : V) (contained : ∀x, E x source → model.IsGraphType x)
    (nonempty : ∃x, E x source) : ∃minimal, E minimal source ∧
      ∀x, E x source → model.GraphRankLe minimal x := by
  have member : Definable E (fun _ : Fin 2 => 0) (fun args => E (args 0) source) :=
    Definable.mem_parameter 0 source
  have rank : Definable E (fun _ : Fin 2 => 0) (fun args => model.GraphRankLe (args 0) (args 1)) :=
    model.graphRankLe_defined 0 1 rfl
  have defined := (model.isGraphType_defined (fun _ : Fin 1 => 0) 0).and (member.and rank).ex_first
  obtain ⟨upward,_,spec⟩ := model.set_exists
    (P := fun x => model.IsGraphType x ∧ ∃y, E y source ∧ model.GraphRankLe y x) defined
  obtain ⟨point,inside⟩ := nonempty
  obtain ⟨minimum,inUpward,least⟩ := model.graphMembership_wellFounded upward
    ⟨point,(spec point).mpr ⟨contained point inside,point,inside,model.graphRank_refl point⟩⟩
  obtain ⟨_,minimal,member,rank⟩ := (spec minimum).mp inUpward
  refine ⟨minimal,member,?_⟩
  intro x hx
  rcases model.graphRank_dichotomy minimal x with below | strict
  · exact below
  · have smaller := model.graphRank_lt_of_lt_of_le strict rank
    obtain ⟨predecessor,edge,lower⟩ := smaller
    exact False.elim (least predecessor ((spec predecessor).mpr
      ⟨model.graphMembership_source edge,x,hx,lower⟩) edge)

end OpenTuring.Theory.NFU.SetModel
