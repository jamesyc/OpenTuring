module
import OpenTuring.SetTheory.Graphs.SingletonLifting.Cycles
import OpenTuring.Theory.NFU.GraphNaturals

/-! Independent clients of the optional Cantorian graph construction.
Every model assumption is displayed; no model existence is asserted. -/
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Membership
open OpenTuring.SetTheory.Cantorian
open OpenTuring.Theory

section SharedCycle
variable {V : Type} {E : V → V → Prop} (graphs : NF.SingletonGraphs E)

example (cs : OpenTuring.SetTheory.Cantorian.Axiom E) (layers : Nat → V) (period : Nat)
    (positive : 0 < period)
    (successor : ∀ n, SingletonImage E (layers n) (layers (n+1)))
    (disjoint : ∀ i j x, i ≤ period → j ≤ period →
      E x (layers i) → E x (layers j) → i = j)
    (closing : Equinumerous E (layers period) (layers 0)) :
    IsStronglyCantorian E (layers 0) :=
  graphs.cycle_strongCantorian cs layers period positive successor disjoint closing
end SharedCycle

section GraphUniverse
variable {V : Type} {S : V → Prop} {E : V → V → Prop} [Nonempty V]
variable (model : NFU.SetModel S E)

example (cs : OpenTuring.SetTheory.Cantorian.Axiom E) {source : V}
    (contained : ∀ x, E x source → model.IsGraphType x)
    (stable : model.GraphStable source) (transitive : model.GraphTransitive source) :
    ∀ x, E x source → model.GraphFixed x :=
  model.graph_stable_fixed cs contained stable transitive

example (infinity : AdjunctionInfinity E) :
    ∃ zero source, model.GraphNaturalCollection zero source :=
  model.graphNaturals_exists infinity

example (infinity : AdjunctionInfinity E) :
    ∃ omega, model.GraphFixed omega ∧ model.GraphInductive omega :=
  model.fixedInfinity_of_adjunctionInfinity infinity
end GraphUniverse
