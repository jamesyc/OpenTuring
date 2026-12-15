module
public import OpenTuring.Theory.NFU.Operations
public import OpenTuring.SetTheory.Membership.StratifiedFormulas.RelationGraph
public import OpenTuring.SetTheory.Graphs.Homogeneous

/-! NFU constructs Boolean relation graphs and supplies the same generic
injection operations as NF. No extensionality for urelements is used. -/
@[expose] public section
namespace OpenTuring.Theory.NFU
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Membership
open NF (Definable HomogeneousGraphs)

namespace SetModel
variable {V : Type u} {S : V → Prop} {E R : V → V → Prop} [Nonempty V]
variable (model : SetModel S E)
include model

theorem relationGraph_exists
    (relation : Definable E (fun _ : Fin 2 => 0) (fun args => R (args 0) (args 1))) :
    ∃ graph, S graph ∧ RelationGraph E R graph :=
  model.set_exists (P := fun p => ∃ x y, R x y ∧ OrderedPair E x y p) relation.relationGraphMember

theorem homogeneousGraphs : HomogeneousGraphs E where
  nonempty := inferInstance
  pair_exists := model.pairing
  relationGraph_exists := fun defined => by
    obtain ⟨graph, _, spec⟩ := model.relationGraph_exists defined
    exact ⟨graph, spec⟩

theorem inverseGraph_exists (graph : V) : ∃ inverse, S inverse ∧ InverseGraph E graph inverse := by
  have defined : Definable E (fun _ : Fin 2 => 0)
      (fun args => At E graph (args 1) (args 0)) := Definable.graph_parameter 1 0 rfl graph
  obtain ⟨inverse, setInverse, spec⟩ := model.relationGraph_exists (R := fun x y => At E graph y x) defined
  refine ⟨inverse, setInverse, fun p => (spec p).trans ?_⟩
  exact ⟨fun ⟨x, y, value, pair⟩ => ⟨y, x, value, pair⟩,
    fun ⟨x, y, value, pair⟩ => ⟨y, x, value, pair⟩⟩

theorem inverseBijection_exists {source target graph : V}
    (bijection : Bijection E source target graph) :
    ∃ inverse, S inverse ∧ InverseGraph E graph inverse ∧ Bijection E target source inverse := by
  obtain ⟨inverse, setInverse, spec⟩ := model.inverseGraph_exists graph
  exact ⟨inverse, setInverse, spec, bijection.inverse model.pairing spec⟩

end SetModel
end OpenTuring.Theory.NFU
