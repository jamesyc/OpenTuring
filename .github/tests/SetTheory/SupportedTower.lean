module
import OTAxiomCheck
import OpenTuring.SetTheory.Supported.TowerSingletonLowering

set_option warningAsError true in
assert_not_imported OpenTuring.Theory.NF.Axioms OpenTuring.Theory.NFU.Semantics
  OpenTuring.Theory.I0.UltrapowerSemantics OpenTuring.Machine.PartialRun

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Supported
open OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

example {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)
    {height : V} (heightIn : height ∈ succ (top : V)) (proper : height ≠ 0) :
    OrdinaryStage (Tower.pool ladder top) (Tower.types ladder top) (Tower.books ladder top)
      (Tower.decoders ladder top) (Tower.actions ladder top) height := Tower.ordinary ladder top heightIn proper

example {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)
    {height level X support : V} (heightIn : height ∈ succ (top : V)) (proper : height ≠ 0)
    (below : level ∈ height) (typed : X ⊆ typeAt (Tower.pool ladder top) (Tower.types ladder top) level)
    (finite : InternallyFinite support) (supportType : support ⊆ tokens (Tower.pool ladder top) height)
    (stable : ∀ graph ∈ automorphisms (Tower.pool ladder top) (Tower.books ladder top) height, Fixes graph support →
      image (value (value (Tower.maps ladder top height) graph) level) X = X) :
    ∃ object ∈ value (Tower.types ladder top) height,
      objectExtension (Tower.pool ladder top) (Tower.books ladder top) (Tower.decoders ladder top) object level = X := by
  obtain ⟨object, typed, extension, _⟩ := Tower.comprehension ladder top heightIn proper below typed finite supportType stable
  exact ⟨object, typed, extension⟩

example {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)
    {high middle low X object : V} (highIn : high ∈ succ (top : V))
    (middleBelow : middle ∈ high) (lowBelow : low ∈ middle) (lowProper : low ≠ 0)
    (typed : X ⊆ value (Tower.types ladder top) low)
    (objectIn : object ∈ value (Tower.types ladder top) high)
    (extension : objectExtension (Tower.pool ladder top) (Tower.books ladder top)
      (Tower.decoders ladder top) object middle = singletonImage low X) :
    ∃ lowered ∈ value (Tower.types ladder top) middle,
      objectExtension (Tower.pool ladder top) (Tower.books ladder top)
        (Tower.decoders ladder top) lowered low = X :=
  Tower.singleton_lowering ladder top highIn middleBelow lowBelow lowProper typed objectIn extension

run_cmd OTAxiomCheck.check .exact OTAxiomCheck.standard [
  `OpenTuring.SetTheory.Supported.Uniform.retained,
  `OpenTuring.SetTheory.Supported.Uniform.namedDecoder,
  `OpenTuring.SetTheory.Supported.StageConstruction.data_proper,
  `OpenTuring.SetTheory.Supported.StageConstruction.equations,
  `OpenTuring.SetTheory.Supported.ordinaryStage_defined,
  `OpenTuring.SetTheory.Supported.StageConstruction.closedLadder_verified,
  `OpenTuring.SetTheory.Supported.Tower.ordinary,
  `OpenTuring.SetTheory.Supported.Tower.comprehension,
  `OpenTuring.SetTheory.Supported.Tower.extensionality,
  `OpenTuring.SetTheory.Supported.Tower.singleton_mem,
  `OpenTuring.SetTheory.Supported.Tower.singleton_marked_support,
  `OpenTuring.SetTheory.Supported.Tower.singleton_action_entry,
  `OpenTuring.SetTheory.Supported.Tower.singleton_lowering]
