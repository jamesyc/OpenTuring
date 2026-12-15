module
public import OpenTuring.Theory.NFU.GraphCollections
public import OpenTuring.Theory.NFU.Closure

/-! The represented transitive closure of a graph type. A fixed generator
has a stable transitive closure, proved by separate image and preimage sets.
This step needs no assertion that the whole fixed-type class is a set. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.SetModel
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Membership
variable {V : Type u} {S : V → Prop} {E : V → V → Prop} [Nonempty V]
variable (model : SetModel S E)

theorem graphClosure_exists (x : V) : ∃closure, S closure ∧
    Generated E (fun a b => model.GraphMembership b a) (model.singleton x) closure :=
  model.generated_exists (model.graphMembership_defined 1 0 rfl) (model.singleton x)

noncomputable def graphClosure (x : V) : V := (model.graphClosure_exists x).choose

theorem graphClosure_spec (x : V) :
    Generated E (fun a b => model.GraphMembership b a) (model.singleton x) (model.graphClosure x) :=
  (model.graphClosure_exists x).choose_spec.2

theorem graphClosure_contains (x : V) : E x (model.graphClosure x) :=
  (model.graphClosure_spec x).includes x ((model.mem_singleton x x).mpr rfl)

theorem graphClosure_transitive (x : V) : model.GraphTransitive (model.graphClosure x) :=
  fun a member b predecessor => (model.graphClosure_spec x).closed a b member predecessor

theorem graphClosure_least {x source : V} (member : E x source)
    (transitive : model.GraphTransitive source) : Subset E (model.graphClosure x) source := by
  apply (model.graphClosure_spec x).least
  · intro y hy
    exact ((model.mem_singleton y x).mp hy).symm ▸ member
  · exact fun a b ha edge => transitive a ha b edge

theorem graphClosure_contained {x : V} (typeX : model.IsGraphType x) :
    ∀y, E y (model.graphClosure x) → model.IsGraphType y := by
  have includes : E x model.graphTypes := (model.mem_graphTypes x).mpr typeX
  have transitive : model.GraphTransitive model.graphTypes :=
    fun _ _ y edge => (model.mem_graphTypes y).mpr (model.graphMembership_source edge)
  exact fun y hy => (model.mem_graphTypes y).mp (model.graphClosure_least includes transitive y hy)

theorem graphClosure_stable {x : V} (fixed : model.GraphFixed x) :
    model.GraphStable (model.graphClosure x) := by
  let closure := model.graphClosure x
  obtain ⟨image,_,imageSpec⟩ := model.graphRaise_image_exists closure
  have imageContains : E x image :=
    (imageSpec x).mpr ⟨x,model.graphClosure_contains x,fixed.2⟩
  have imageTransitive : model.GraphTransitive image := by
    intro raised member lower edge
    obtain ⟨original,inside,rfl⟩ := (imageSpec raised).mp member
    obtain ⟨predecessor,before,same⟩ := (model.graphRaise_members original lower).mp edge
    exact (imageSpec lower).mpr
      ⟨predecessor,model.graphClosure_transitive x original inside predecessor before,same⟩
  have toImage : Subset E closure image := model.graphClosure_least imageContains imageTransitive
  obtain ⟨preimage,_,preimageSpec⟩ := model.graphRaise_preimage_exists closure
  have preimageContains : E x preimage :=
    (preimageSpec x).mpr ⟨fixed.1,fixed.2.symm ▸ model.graphClosure_contains x⟩
  have preimageTransitive : model.GraphTransitive preimage := by
    intro a member b edge
    have raisedInside := ((preimageSpec a).mp member).2
    have raisedEdge : model.GraphMembership (model.graphRaise b) (model.graphRaise a) :=
      (model.graphRaise_members a _).mpr ⟨b,edge,rfl⟩
    exact (preimageSpec b).mpr ⟨model.graphMembership_source edge,
      model.graphClosure_transitive x (model.graphRaise a) raisedInside (model.graphRaise b) raisedEdge⟩
  have toPreimage : Subset E closure preimage :=
    model.graphClosure_least preimageContains preimageTransitive
  intro y
  constructor
  · intro member
    exact (imageSpec y).mp (toImage y member)
  · rintro ⟨original,member,same⟩
    exact same ▸ ((preimageSpec original).mp (toPreimage original member)).2

end OpenTuring.Theory.NFU.SetModel
