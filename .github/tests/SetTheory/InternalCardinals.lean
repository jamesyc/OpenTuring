module
import OTAxiomCheck
import OpenTuring.SetTheory.Classes.ConstructibleCardinality
import OpenTuring.SetTheory.Order.SuccessorCardinal
import OpenTuring.SetTheory.Classes.Coded.SkolemSemantics
import OpenTuring.SetTheory.Recursion.FiniteWitnessHull
import OpenTuring.SetTheory.Classes.ConstructibleHereditary

set_option warningAsError true in
assert_not_imported OpenTuring.Theory.NF.Axioms OpenTuring.Theory.NFU.Semantics
  OpenTuring.Theory.I0.UltrapowerSemantics OpenTuring.Machine.PartialRun

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Classes

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

example {a : V} (ordinal : IsOrdinal a) (infinite : (ω : V) ⊆ a) : (a ×ˢ a) ≋ a :=
  infinite_ordinal_square ordinal infinite

example (order : DefinableGlobalWellOrder V) {k domain f : V}
    (ordinal : IsOrdinal k) (infinite : (ω : V) ⊆ k) (small : domain ≤# k)
    (fn : f ∈ successorCardinal k ^ domain) :
    ∃ bound ∈ successorCardinal k, ∀ x ∈ domain, value f x ∈ bound :=
  order.successorCardinal_range_bound ordinal infinite small fn

example (order : DefinableGlobalWellOrder V) {k : V}
    (ordinal : IsOrdinal k) (infinite : (ω : V) ⊆ k) (a : Ordinal V)
    (index : (a : V) ⊆ k) : relativeConstructibleStage (∅ : V) (a : V) ≤# k :=
  constructibleStage_cardLE order ordinal infinite a index

example (order : DefinableGlobalWellOrder V)
    (constructible : ∀ x : V, RelativeConstructible ∅ x) {x k : V}
    (ordinal : IsOrdinal k) (infinite : (ω : V) ⊆ k) :
    x ∈ relativeConstructibleStage (∅ : V) (successorCardinal k) ↔ HereditaryBound x k :=
  mem_constructibleSuccessor_iff order constructible ordinal infinite

run_cmd OTAxiomCheck.check .exact OTAxiomCheck.standard [
  `OpenTuring.SetTheory.Order.infinite_ordinal_square,
  `OpenTuring.SetTheory.Order.DefinableGlobalWellOrder.segment_collapse,
  `OpenTuring.SetTheory.Order.DefinableGlobalWellOrder.successorCardinal_range_bound,
  `OpenTuring.SetTheory.Order.DefinableGlobalWellOrder.tupleUniverse_cardLE,
  `OpenTuring.SetTheory.Classes.constructibleStage_cardLE,
  `OpenTuring.SetTheory.Classes.SkolemClosed.elementary,
  `OpenTuring.SetTheory.Classes.elementary_hull_collapse_exists,
  `OpenTuring.SetTheory.Recursion.finite_witness_hull_exists,
  `OpenTuring.SetTheory.Classes.CondensationHull.definableSubsets_image,
  `OpenTuring.SetTheory.Classes.CondensationHull.stage_image,
  `OpenTuring.SetTheory.Classes.constructible_small_collapse,
  `OpenTuring.SetTheory.Classes.mem_constructibleSuccessor_iff]
