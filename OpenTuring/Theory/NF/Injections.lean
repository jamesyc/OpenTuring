module
public import OpenTuring.Theory.NF.RelationGraph
public import OpenTuring.Theory.NF.FiniteOperations
public import OpenTuring.SetTheory.Graphs.Homogeneous

/-! Pure NF supplies the generic homogeneous graph-construction capability.
The shared injection proofs also serve weak-extensional membership theories. -/
@[expose] public section
namespace OpenTuring.Theory.NF
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Membership
variable {V : Type u} {E : V → V → Prop}

namespace SetModel
variable (model : SetModel E)
include model

theorem homogeneousGraphs : HomogeneousGraphs E where
  nonempty := model.nonempty
  pair_exists := model.pair_exists
  relationGraph_exists := model.relationGraph_exists

end SetModel
end OpenTuring.Theory.NF
