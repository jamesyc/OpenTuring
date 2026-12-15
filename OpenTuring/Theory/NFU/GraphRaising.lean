module

public import OpenTuring.Theory.NFU.GraphTypes

/-! The type-raising embedding and gluing operation on graph types.
The map raises ambient type by six. Its restriction to a stable collection
is not assumed homogeneous: that later conclusion needs a Cantorian bridge.
-/

@[expose] public section
namespace OpenTuring.Theory.NFU
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Membership
open NF (Definable)

namespace SetModel
variable {V : Type u} {S : V → Prop} {E : V → V → Prop} [Nonempty V]
variable (model : SetModel S E)

noncomputable def graphRaise (x : V) : V := model.graphType model.graphMembershipGraph x

theorem graphRaise_isGraphType (x : V) : model.IsGraphType (model.graphRaise x) :=
  ⟨model.graphMembershipGraph, x, model.graphMembershipGraph_wellFounded, rfl⟩

theorem graphRaise_defined {n : Nat} {types : Fin n → Int} (x result : Fin n)
    (level : types result = types x + 6) :
    Definable E types (fun args => model.graphRaise (args x) = args result) :=
  model.graphType_parameter_defined model.graphMembershipGraph x result level

theorem graphRaise_members (x y : V) : model.GraphMembership y (model.graphRaise x) ↔
    ∃ z, model.GraphMembership z x ∧ model.graphRaise z = y := by
  rw [graphRaise, model.graphMembership_iff model.graphMembershipGraph_wellFounded]
  exact exists_congr fun z => and_congr (model.graphMembershipGraph_value z x) Iff.rfl

theorem graph_bisimilar_eq {x y : V} (xType : model.IsGraphType x) (yType : model.IsGraphType y)
    (related : Bisimilar E model.graphMembershipGraph model.graphMembershipGraph x y) : x = y := by
  let P : V → Prop := fun a => model.IsGraphType a → ∀ b,
    model.IsGraphType b → Bisimilar E model.graphMembershipGraph model.graphMembershipGraph a b → a = b
  have firstType : Definable E (fun _ : Fin 1 => 0)
      (fun args => model.IsGraphType (args 0)) := model.isGraphType_defined _ 0
  have otherType : Definable E (fun _ : Fin 2 => 0)
      (fun args => model.IsGraphType (args 0)) := model.isGraphType_defined _ 0
  have sameClass : Definable E (fun _ : Fin 2 => 0)
      (fun args => Bisimilar E model.graphMembershipGraph model.graphMembershipGraph (args 1) (args 0)) :=
    Definable.bisimilar_parameters _ _ 1 0 rfl
  have equal : Definable E (fun _ : Fin 2 => 0) (fun args => args 1 = args 0) :=
    Definable.eq 1 0 rfl
  have defined : Definable E (fun _ : Fin 1 => 0) (fun args => P (args 0)) :=
    firstType.imp (otherType.imp (sameClass.imp equal)).all_first
  have all : ∀ a, P a := by
    apply model.graph_induction model.graphMembershipGraph_wellFounded defined
    intro a ih ha b hb linked
    apply model.graphMembership_extensional ha hb
    intro predecessor
    constructor
    · intro beforeA
      obtain ⟨beforeB, edgeB, paired⟩ := linked.backForth.1 predecessor
        ((model.graphMembershipGraph_value predecessor a).mpr beforeA)
      have edgeB' := (model.graphMembershipGraph_value beforeB b).mp edgeB
      have same := ih predecessor ((model.graphMembershipGraph_value predecessor a).mpr beforeA)
        (model.graphMembership_source beforeA) beforeB (model.graphMembership_source edgeB') paired
      exact same.symm ▸ edgeB'
    · intro beforeB
      obtain ⟨beforeA, edgeA, paired⟩ := linked.backForth.2 predecessor
        ((model.graphMembershipGraph_value predecessor b).mpr beforeB)
      have edgeA' := (model.graphMembershipGraph_value beforeA a).mp edgeA
      have same := ih beforeA edgeA (model.graphMembership_source edgeA')
        predecessor (model.graphMembership_source beforeB) paired
      exact same ▸ edgeA'
  exact all x xType y yType related

theorem graphRaise_injective {x y : V} (xType : model.IsGraphType x) (yType : model.IsGraphType y)
    (same : model.graphRaise x = model.graphRaise y) : x = y :=
  model.graph_bisimilar_eq xType yType
    ((model.graphType_eq_iff model.graphMembershipGraph_wellFounded
      model.graphMembershipGraph_wellFounded x y).mp same)

theorem empty_not_graphType : ¬model.IsGraphType model.empty := by
  rintro ⟨relation, root, founded, same⟩
  have member := model.graphType_self_member founded root
  rw [same] at member
  exact model.empty_spec _ member

/-- Attach a fresh root to a represented collection of graph types. Its
extension is exactly the type-raised image of that collection. -/
theorem graph_gluing (source : V) (contained : ∀ x, E x source → model.IsGraphType x) :
    ∃ result, model.IsGraphType result ∧ ∀ y, model.GraphMembership y result ↔
      ∃ x, E x source ∧ model.graphRaise x = y := by
  let R : V → V → Prop := fun x y => model.GraphMembership x y ∨ (E x source ∧ y = model.empty)
  have defined : Definable E (fun _ : Fin 2 => 0) (fun args => R (args 0) (args 1)) :=
    (model.graphMembership_defined 0 1 rfl).or
      ((Definable.mem_parameter 0 source).and (Definable.eq_parameter 1 model.empty))
  obtain ⟨relation, _, graph⟩ := model.relationGraph_exists defined
  have lookup : ∀ x y, At E relation x y ↔ R x y := fun _ _ => graph.value model.pairing
  have founded : InternallyWellFounded E (At E relation) := by
    classical
    intro test nonempty
    by_cases meets : ∃ x, E x test ∧ model.IsGraphType x
    · have selected : Definable E (fun _ : Fin 1 => 0)
          (fun args => E (args 0) test ∧ model.IsGraphType (args 0)) :=
        (Definable.mem_parameter 0 test).and (model.isGraphType_defined _ 0)
      obtain ⟨intersection, _, members⟩ := model.set_exists
        (P := fun x => E x test ∧ model.IsGraphType x) (t := 0) selected
      obtain ⟨point, pointTest, pointType⟩ := meets
      obtain ⟨minimal, member, least⟩ := model.graphMembership_wellFounded intersection
        ⟨point, (members point).mpr ⟨pointTest, pointType⟩⟩
      obtain ⟨minimalTest, minimalType⟩ := (members minimal).mp member
      refine ⟨minimal, minimalTest, ?_⟩
      intro earlier earlierTest edge
      rcases (lookup earlier minimal).mp edge with old | ⟨_, fresh⟩
      · exact least earlier ((members earlier).mpr ⟨earlierTest, model.graphMembership_source old⟩) old
      · exact model.empty_not_graphType (fresh ▸ minimalType)
    · obtain ⟨point, pointTest⟩ := nonempty
      refine ⟨point, pointTest, ?_⟩
      intro earlier earlierTest edge
      rcases (lookup earlier point).mp edge with old | ⟨inside, _⟩
      · exact meets ⟨earlier, earlierTest, model.graphMembership_source old⟩
      · exact meets ⟨earlier, earlierTest, contained earlier inside⟩
  let identity : V → V → Prop := fun x y => model.IsGraphType x ∧ x = y
  have identityDefined : Definable E (fun _ : Fin 2 => 0)
      (fun args => identity (args 0) (args 1)) :=
    (model.isGraphType_defined _ 0).and (Definable.eq 0 1 rfl)
  obtain ⟨bridge, _, bridgeGraph⟩ := model.relationGraph_exists identityDefined
  have valid : Bisimulation (At E relation) (At E model.graphMembershipGraph) identity := by
    rintro x _ ⟨xType, rfl⟩
    constructor
    · intro a edge
      have member : model.GraphMembership a x := by
        rcases (lookup a x).mp edge with old | ⟨_, same⟩
        · exact old
        · exact False.elim (model.empty_not_graphType (same ▸ xType))
      exact ⟨a, (model.graphMembershipGraph_value a x).mpr member,
        model.graphMembership_source member, rfl⟩
    · intro a edge
      have member := (model.graphMembershipGraph_value a x).mp edge
      exact ⟨a, (lookup a x).mpr (.inl member), model.graphMembership_source member, rfl⟩
  have sameType : ∀ x, model.IsGraphType x → model.graphType relation x = model.graphRaise x := by
    intro x xType
    apply (model.graphType_eq_iff founded model.graphMembershipGraph_wellFounded x x).mpr
    exact ⟨bridge, valid.congr (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
      (fun _ _ => (bridgeGraph.value model.pairing).symm),
      (bridgeGraph.value model.pairing).mpr ⟨xType, rfl⟩⟩
  refine ⟨model.graphType relation model.empty, ⟨relation, model.empty, founded, rfl⟩, ?_⟩
  intro y
  rw [model.graphMembership_iff founded]
  constructor
  · rintro ⟨x, edge, value⟩
    have inside : E x source := by
      rcases (lookup x model.empty).mp edge with old | ⟨inside, _⟩
      · exact False.elim (model.empty_not_graphType (model.graphMembership_target old))
      · exact inside
    exact ⟨x, inside, (sameType x (contained x inside)).symm.trans value⟩
  · rintro ⟨x, inside, value⟩
    exact ⟨x, (lookup x model.empty).mpr (.inr ⟨inside, rfl⟩),
      (sameType x (contained x inside)).trans value⟩

end SetModel
end OpenTuring.Theory.NFU
