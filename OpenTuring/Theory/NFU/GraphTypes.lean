module

public import OpenTuring.Theory.NFU.PointedGraphs

/-! Extensional membership between represented graph types.
The membership graph is homogeneous at graph-type level, even though forming
a graph type from its root raises type by six. The well-foundedness theorem
is internal and does not convert a model's relation into an externally
well-founded Lean relation.
-/

@[expose] public section
namespace OpenTuring.Theory.NFU
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Membership
open NF (Definable)

namespace SetModel
variable {V : Type u} {S : V → Prop} {E : V → V → Prop} [Nonempty V]
variable (model : SetModel S E)

def GraphMembership (x y : V) : Prop :=
  ∃ relation root vertex, InternallyWellFounded E (At E relation) ∧
    At E relation vertex root ∧ model.graphType relation vertex = x ∧ model.graphType relation root = y

theorem graphMembership_defined {n : Nat} {types : Fin n → Int} (x y : Fin n)
    (same : types x = types y) :
    Definable E types (fun args => model.GraphMembership (args x) (args y)) := by
  let t := types x - 6
  let inner : Fin (n+3) → Int := Fin.cases t (Fin.cases t (Fin.cases (t+3) types))
  let rel : Fin (n+3) := (0 : Fin (n+1)).succ.succ
  let root : Fin (n+3) := (0 : Fin (n+2)).succ
  have founded : Definable E inner
      (fun args => InternallyWellFounded E (At E (args rel))) :=
    Definable.internallyWellFounded rel
  have edge : Definable E inner (fun args => At E (args rel) (args 0) (args root)) :=
    Definable.graphAt rel 0 root rfl rfl
  have source : Definable E inner
      (fun args => model.graphType (args rel) (args 0) = args x.succ.succ.succ) :=
    model.graphType_defined rel 0 x.succ.succ.succ rfl
      (by change types x = (types x - 6) + 6; omega)
  have target : Definable E inner
      (fun args => model.graphType (args rel) (args root) = args y.succ.succ.succ) :=
    model.graphType_defined rel root y.succ.succ.succ rfl
      (by change types y = (types x - 6) + 6; omega)
  exact (founded.and (edge.and (source.and target))).ex_first.ex_first.ex_first

theorem graphMembership_source {x y : V} (member : model.GraphMembership x y) : model.IsGraphType x := by
  obtain ⟨relation, _, vertex, founded, _, same, _⟩ := member
  exact ⟨relation, vertex, founded, same⟩

theorem graphMembership_target {x y : V} (member : model.GraphMembership x y) : model.IsGraphType y := by
  obtain ⟨relation, root, _, founded, _, _, same⟩ := member
  exact ⟨relation, root, founded, same⟩

/-- Membership can be read from any representative of the target type. -/
theorem graphMembership_iff {relation : V} (founded : InternallyWellFounded E (At E relation))
    (root x : V) : model.GraphMembership x (model.graphType relation root) ↔
      ∃ vertex, At E relation vertex root ∧ model.graphType relation vertex = x := by
  constructor
  · rintro ⟨other, otherRoot, otherVertex, otherFounded, edge, source, target⟩
    have roots : Bisimilar E other relation otherRoot root :=
      (model.graphType_eq_iff otherFounded founded otherRoot root).mp target
    obtain ⟨vertex, matchedEdge, related⟩ := roots.backForth.1 otherVertex edge
    have typesSame := (model.graphType_eq_iff otherFounded founded otherVertex vertex).mpr related
    exact ⟨vertex, matchedEdge, typesSame.symm.trans source⟩
  · exact fun ⟨vertex, edge, source⟩ => ⟨relation, root, vertex, founded, edge, source, rfl⟩

theorem graphMembership_extensional {x y : V} (xType : model.IsGraphType x)
    (yType : model.IsGraphType y)
    (same : ∀ z, model.GraphMembership z x ↔ model.GraphMembership z y) : x = y := by
  obtain ⟨r, a, rFounded, rfl⟩ := xType
  obtain ⟨s, b, sFounded, rfl⟩ := yType
  let bridgeRelation : V → V → Prop := fun u v => Bisimilar E r s u v ∨ (u = a ∧ v = b)
  have defined : Definable E (fun _ : Fin 2 => 0)
      (fun args => bridgeRelation (args 0) (args 1)) :=
    (Definable.bisimilar_parameters r s 0 1 rfl).or
      ((Definable.eq_parameter 0 a).and (Definable.eq_parameter 1 b))
  obtain ⟨bridge, _, graph⟩ := model.relationGraph_exists defined
  have valid : Bisimulation (At E r) (At E s) bridgeRelation := by
    intro u v related
    rcases related with old | ⟨eqU, eqV⟩
    · have h := old.backForth
      exact ⟨fun lower edge => by
          obtain ⟨upper, edge', linked⟩ := h.1 lower edge
          exact ⟨upper, edge', .inl linked⟩,
        fun upper edge => by
          obtain ⟨lower, edge', linked⟩ := h.2 upper edge
          exact ⟨lower, edge', .inl linked⟩⟩
    · subst u
      subst v
      constructor
      · intro lower edge
        have inLeft := (model.graphMembership_iff rFounded a (model.graphType r lower)).mpr
          ⟨lower, edge, rfl⟩
        obtain ⟨upper, edge', typesSame⟩ :=
          (model.graphMembership_iff sFounded b (model.graphType r lower)).mp ((same _).mp inLeft)
        exact ⟨upper, edge', .inl ((model.graphType_eq_iff rFounded sFounded lower upper).mp typesSame.symm)⟩
      · intro upper edge
        have inRight := (model.graphMembership_iff sFounded b (model.graphType s upper)).mpr
          ⟨upper, edge, rfl⟩
        obtain ⟨lower, edge', typesSame⟩ :=
          (model.graphMembership_iff rFounded a (model.graphType s upper)).mp ((same _).mpr inRight)
        exact ⟨lower, edge', .inl ((model.graphType_eq_iff rFounded sFounded lower upper).mp typesSame)⟩
  apply (model.graphType_eq_iff rFounded sFounded a b).mpr
  exact ⟨bridge, valid.congr (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
    (fun _ _ => (graph.value model.pairing).symm),
    (graph.value model.pairing).mpr (.inr ⟨rfl, rfl⟩)⟩

theorem graphMembership_wellFounded : InternallyWellFounded E model.GraphMembership := by
  classical
  intro source nonempty
  obtain ⟨x, member⟩ := nonempty
  by_cases graph : model.IsGraphType x
  · obtain ⟨relation, root, founded, rfl⟩ := graph
    have value : Definable E (Fin.cases 6 (fun _ : Fin 1 => 0))
        (fun args => model.graphType relation (args 1) = args 0) :=
      model.graphType_parameter_defined relation 1 0 rfl
    have belongs : Definable E (Fin.cases 6 (fun _ : Fin 1 => 0))
        (fun args => E (args 0) source) := Definable.mem_parameter 0 source
    have predicate := value.substitute (f := fun args => model.graphType relation (args 0))
      (P := fun point _ => E point source) belongs
    obtain ⟨preimage, _, preimageSpec⟩ := model.set_exists
      (P := fun a => E (model.graphType relation a) source) (t := 0) predicate
    obtain ⟨minimal, inside, least⟩ := founded preimage ⟨root, (preimageSpec root).mpr member⟩
    refine ⟨model.graphType relation minimal, (preimageSpec minimal).mp inside, ?_⟩
    intro y inSource predecessor
    obtain ⟨vertex, edge, valueEq⟩ := (model.graphMembership_iff founded minimal y).mp predecessor
    apply least vertex ((preimageSpec vertex).mpr (valueEq.symm ▸ inSource))
    exact edge
  · exact ⟨x, member, fun y _ edge => graph (model.graphMembership_target edge)⟩

theorem graphMembership_graph_exists :
    ∃ graph, S graph ∧ RelationGraph E model.GraphMembership graph :=
  model.relationGraph_exists (model.graphMembership_defined 0 1 rfl)

noncomputable def graphMembershipGraph : V := model.graphMembership_graph_exists.choose

theorem graphMembershipGraph_spec : RelationGraph E model.GraphMembership model.graphMembershipGraph :=
  model.graphMembership_graph_exists.choose_spec.2

theorem graphMembershipGraph_value (x y : V) :
    At E model.graphMembershipGraph x y ↔ model.GraphMembership x y :=
  model.graphMembershipGraph_spec.value model.pairing

theorem graphMembershipGraph_wellFounded : InternallyWellFounded E (At E model.graphMembershipGraph) :=
  model.graphMembership_wellFounded.subrelation (fun x y edge => (model.graphMembershipGraph_value x y).mp edge)

end SetModel
end OpenTuring.Theory.NFU
