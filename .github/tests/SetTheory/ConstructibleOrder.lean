module
import OTAxiomCheck
import OpenTuring.SetTheory.Classes.ConstructibleLadder
import OpenTuring.SetTheory.Order.ClosedPoolOperations

set_option warningAsError true in
assert_not_imported OpenTuring.Theory.NF.Axioms OpenTuring.Theory.NFU.Semantics
  OpenTuring.Theory.I0.UltrapowerSemantics OpenTuring.Machine.PartialRun

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Classes
open OpenTuring.SetTheory.Order

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

example : (ConstructiblePoint (∅ : V))↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖 := constructible_zfc

noncomputable example : DefinableGlobalWellOrder (ConstructiblePoint (∅ : V)) :=
  constructibleGlobalWellOrder

local instance : (ConstructiblePoint (∅ : V))↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := class_zf (∅ : V)

example (x : ConstructiblePoint (∅ : V)) :
    RelativeConstructible (∅ : ConstructiblePoint (∅ : V)) x := constructible_universe x

example {k : ConstructiblePoint (∅ : V)} (ordinal : IsOrdinal k)
    (infinite : (ω : ConstructiblePoint (∅ : V)) ⊆ k) :
    ClosedPool (constructibleGlobalWellOrder (V := V))
      (relativeConstructibleStage ∅ (successorCardinal k)) :=
  constructible_closed_pool ordinal infinite

noncomputable example : ClosedLadder (constructibleGlobalWellOrder (V := V)) := constructibleLadder

-- Model-theoretic hypotheses remain explicit.  Only Lean's ordinary
-- classical kernel axioms occur in the actual host constructions.
run_cmd OTAxiomCheck.check .exact OTAxiomCheck.standard [
  `OpenTuring.SetTheory.Classes.constructible_enumerated_hierarchy,
  `OpenTuring.SetTheory.Classes.constructible_choice,
  `OpenTuring.SetTheory.Classes.constructible_zfc,
  `OpenTuring.SetTheory.Classes.constructibleGlobalWellOrder,
  `OpenTuring.SetTheory.Classes.constructible_universe,
  `OpenTuring.SetTheory.Classes.constructible_closed_pool,
  `OpenTuring.SetTheory.Classes.constructibleLadder,
  `OpenTuring.SetTheory.Order.ClosedLadder.prefix_agrees,
  `OpenTuring.SetTheory.Order.ClosedPool.finite]
