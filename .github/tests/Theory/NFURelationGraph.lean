module
import OpenTuring.Theory.NFU.RelationGraph

/-! NFU supplies the shared homogeneous graph interface without importing
the model, comprehension adapter or unguarded extensionality of NF. -/
set_option warningAsError true
assert_not_imported OpenTuring.Theory.NF.Axioms OpenTuring.Theory.NF.Semantics
assert_not_imported OpenTuring.Theory.NF.Graphs OpenTuring.Theory.NF.Definability
assert_not_imported OpenTuring.Theory.NF.CantorianSets OpenTuring.Theory.NFU.Infinity

open OpenTuring.Theory
open OpenTuring.SetTheory.Membership

example {V : Type u} [Nonempty V] {S : V → Prop} {E : V → V → Prop}
    (model : NFU.SetModel S E) : NF.HomogeneousGraphs E :=
  model.homogeneousGraphs

example {V : Type u} [Nonempty V] {S : V → Prop} {E : V → V → Prop}
    (model : NFU.SetModel S E) (graph : V) :
    ∃ inverse, S inverse ∧ InverseGraph E graph inverse :=
  model.inverseGraph_exists graph
