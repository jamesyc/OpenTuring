module
import OTAxiomCheck
import OpenTuring.SetTheory.Supported.TypedOperationActions

set_option warningAsError true
assert_not_imported OpenTuring.Theory.NF.Axioms OpenTuring.Theory.NFU.Syntax
  OpenTuring.SetTheory.Cantorian.Basic OpenTuring.RegisterMachine.Basic

run_cmd OTAxiomCheck.check .exact OTAxiomCheck.standard [
  `OpenTuring.SetTheory.Supported.Tower.TypedOperations.two_stage_comprehension,
  `OpenTuring.SetTheory.Supported.Tower.TypedOperations.unordered_defined,
  `OpenTuring.SetTheory.Supported.Tower.TypedOperations.intersection_defined,
  `OpenTuring.SetTheory.Supported.Tower.TypedOperations.complement_defined,
  `OpenTuring.SetTheory.Supported.Tower.TypedOperations.singletonGraph_function,
  `OpenTuring.SetTheory.Supported.Tower.TypedOperations.unorderedGraph_extension,
  `OpenTuring.SetTheory.Supported.Tower.TypedOperations.intersectionGraph_extension,
  `OpenTuring.SetTheory.Supported.Tower.TypedOperations.complementGraph_extension,
  `OpenTuring.SetTheory.Supported.Tower.TypedOperations.unordered_self,
  `OpenTuring.SetTheory.Supported.Tower.TypedOperations.intersection_self,
  `OpenTuring.SetTheory.Supported.Tower.TypedOperations.complement_involutive,
  `OpenTuring.SetTheory.Supported.Tower.TypedOperations.action_entry_of_membership,
  `OpenTuring.SetTheory.Supported.Tower.TypedOperations.unordered_action_entry,
  `OpenTuring.SetTheory.Supported.Tower.TypedOperations.intersection_action_entry,
  `OpenTuring.SetTheory.Supported.Tower.TypedOperations.complement_action_entry,
  `OpenTuring.SetTheory.Supported.Tower.TypedOperations.singleton_action_value,
  `OpenTuring.SetTheory.Supported.Tower.TypedOperations.unordered_action_value,
  `OpenTuring.SetTheory.Supported.Tower.TypedOperations.intersection_action_value,
  `OpenTuring.SetTheory.Supported.Tower.TypedOperations.complement_action_value]

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Supported
open OpenTuring.SetTheory.Supported.Tower
open OpenTuring.SetTheory.Supported.Tower.TypedOperations

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The relative-complement constructor is an actual represented involution
on the upper stage. The function is constructed here, not supplied. -/
example {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)
    {lower upper : V} (upperIn : upper ∈ succ (top : V))
    (lowerProper : lower ≠ 0) (below : lower ∈ upper) :
    ∃ graph ∈ value (types ladder top) upper ^ value (types ladder top) upper,
      ∀ object ∈ value (types ladder top) upper, value graph (value graph object) = object := by
  have upperProper : upper ≠ 0 := fun empty => not_mem_empty (by simpa only [empty,zero_def] using below)
  refine ⟨complementGraph ladder top lower upper,complementGraph_function ladder top upperIn upperProper,?_⟩
  intro object inside
  rw [complementGraph_value ladder top inside,
    complementGraph_value ladder top (complement_mem ladder top upperIn upperProper object)]
  exact complement_involutive ladder top upperIn lowerProper below inside

/-- A graph lookup yields exactly the required unordered extension. -/
example {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)
    {lower upper first second : V} (upperIn : upper ∈ succ (top : V))
    (lowerProper : lower ≠ 0) (below : lower ∈ upper)
    (firstIn : first ∈ value (types ladder top) lower)
    (secondIn : second ∈ value (types ladder top) lower) :
    objectExtension (pool ladder top) (books ladder top) (decoders ladder top)
      (value (unorderedGraph ladder top lower upper) (⟨first,second⟩ₖ : V)) lower = ({first,second} : V) :=
  unorderedGraph_extension ladder top upperIn lowerProper below firstIn secondIn

/-- Local selector compatibility uses the constructed action, including
its actual derivative at the lower stage. -/
example {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)
    {lower upper graph first second : V} (upperIn : upper ∈ succ (top : V))
    (lowerProper : lower ≠ 0) (below : lower ∈ upper)
    (graphIn : graph ∈ automorphisms (pool ladder top) (books ladder top) upper)
    (firstIn : first ∈ value (types ladder top) lower)
    (secondIn : second ∈ value (types ladder top) lower) :
    value (value (value (actions ladder top) upper) graph) (unorderedObject ladder top lower upper first second) =
      unorderedObject ladder top lower upper
        (value (value (value (actions ladder top) lower) (derivative (pool ladder top) lower upper graph)) first)
        (value (value (value (actions ladder top) lower) (derivative (pool ladder top) lower upper graph)) second) :=
  unordered_action_value ladder top upperIn lowerProper below graphIn firstIn secondIn
