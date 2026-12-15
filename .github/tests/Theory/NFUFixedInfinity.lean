module
import OTAxiomCheck
import OpenTuring.Theory.NFU.FixedInfinity

/-! The extension supplies adjunction Infinity, not a fixed-point universe
with its own inductive set, and need not supply full CS. -/
set_option warningAsError true
assert_not_imported OpenTuring.Theory.NFU.GraphRanks OpenTuring.Theory.NFU.GraphProjection
assert_not_imported OpenTuring.SetTheory.Cantorian.Basic OpenTuring.Theory.NFU.GraphStableFixed
assert_not_imported OpenTuring.Theory.NFU.GraphNaturals OpenTuring.Theory.NFU.Infinity
assert_not_imported OpenTuring.Theory.NFU.FixedZF OpenTuring.Theory.NFU.FixedSchemas
assert_not_imported OpenTuring.Theory.NF.Semantics OpenTuring.Theory.ZF.Axioms

open OpenTuring.Theory.NFU
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Membership
variable {V : Type u} {S : V → Prop} {E : V → V → Prop} [Nonempty V]
variable (model : SetModel S E)

example {source : V} (contained : ∀x, E x source → model.IsGraphType x)
    (stable : model.GraphStable source) :
    ∃w, model.GraphFixed w ∧ ∀y, model.GraphMembership y w ↔ E y source :=
  model.graph_glue_stable contained stable

example (infinity : AdjunctionInfinity E) :
    ∃omega, model.GraphFixed omega ∧ model.GraphInductive omega :=
  model.fixedInfinity_of_adjunctionInfinity infinity

example (infinity : AdjunctionInfinity E) :
    ∃start : model.FixedPoint, Inductive model.FixedMembership start :=
  model.fixed_inductive_of_adjunctionInfinity infinity

-- An arbitrary extension with hereditary fixedness can use the stable-collection API.
example (hereditary : ∀{a x}, model.GraphFixed a → model.GraphMembership x a → model.GraphFixed x)
    {source : V} (contained : ∀x, E x source → model.IsGraphType x)
    (stable : model.GraphStable source) (transitive : model.GraphTransitive source) :
    ∀x, E x source → model.GraphFixed x :=
  model.stableFixed_iff_fixedMembers.mpr hereditary source contained stable transitive

run_cmd OTAxiomCheck.check .exact OTAxiomCheck.standard [
  `OpenTuring.Theory.NFU.SetModel.graph_glue_stable,
  `OpenTuring.Theory.NFU.SetModel.stableFixed_iff_fixedMembers,
  `OpenTuring.Theory.NFU.SetModel.fixedInfinity_of_adjunctionInfinity,
  `OpenTuring.Theory.NFU.SetModel.fixed_inductive_of_adjunctionInfinity]
