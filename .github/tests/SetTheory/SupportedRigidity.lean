module
import OTAxiomCheck
import OpenTuring.SetTheory.Supported.RelationTransport
import OpenTuring.SetTheory.Supported.RigidityTerminalSupports
import OpenTuring.SetTheory.Supported.FiniteChainSupportBounds
import OpenTuring.SetTheory.Supported.TowerPrefixSupportBounds
import OpenTuring.SetTheory.Supported.TowerChainPrefixSupports
import OpenTuring.SetTheory.Supported.RigidityGraphDescent
import OpenTuring.SetTheory.Supported.ReversedPositions
import OpenTuring.SetTheory.Order.FiniteCanonicalDomains

set_option warningAsError true
assert_not_imported OpenTuring.Theory.NF.Axioms OpenTuring.Theory.NFU.Semantics
  OpenTuring.Theory.I0.UltrapowerSemantics OpenTuring.Machine.PartialRun

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Supported
open OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/- This uses the represented internal chain, with an arbitrary internal
natural length. Its terminal support acquires the penultimate marker as
a theorem of the actual token lift and closure. -/
example {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)
    {levels last object : V} (chain : LevelChain (Tower.pool ladder top) levels (succ last))
    (bounded : znth levels (succ last) ∈ succ (top : V))
    (proper : znth levels (succ last) ≠ 0)
    (member : object ∈ value (Tower.types ladder top) (znth levels (succ last))) :
    ∃ support ∈ Tower.pool ladder top,
      MarkedFiniteSupport (Tower.pool ladder top) (Tower.books ladder top) (znth levels 0)
        (znth levels last) support ∧
      Supports (automorphisms (Tower.pool ladder top) (Tower.books ladder top) (znth levels 0))
        (fun graph => Tower.chainAction ladder top levels (succ last) graph object = object) support :=
  Tower.chain_terminal_marked_support ladder top chain bounded proper member

/- A four-level frame acts at its lowest sort by three successive
derivatives. Common support there still bounds the set by the ladder
cardinal at the top of this frame. -/
example {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)
    (levels : Fin 4 → V) (bounded : ∀ i, levels i ∈ succ (top : V))
    (proper : ∀ i, levels i ≠ 0)
    (increases : ∀ i : Fin 3, levels i.castSucc ∈ levels i.succ)
    {members support : V} (typed : members ⊆ value (Tower.types ladder top) (levels 0))
    (finite : InternallyFinite support)
    (supportType : support ⊆ tokens (Tower.pool ladder top) (levels (Fin.last 3)))
    (supported : ∀ object ∈ members,
      Supports (automorphisms (Tower.pool ladder top) (Tower.books ladder top) (levels (Fin.last 3)))
        (fun graph => preobjectAct (Tower.maps ladder top (levels 0))
          (chainTokenMaps (Tower.pool ladder top) levels graph 0) object = object) support) :
    members ≤# ladder.level (succ (levels (Fin.last 3))) :=
  Tower.finite_chain_common_support_bound ladder top levels bounded proper increases
    0 typed finite supportType supported

run_cmd OTAxiomCheck.check .subset OTAxiomCheck.standard [
  `OpenTuring.SetTheory.Order.finite_backward_induction,
  `OpenTuring.SetTheory.Supported.supports_unique_preimage,
  `OpenTuring.SetTheory.Supported.supports_unique_preimage_union,
  `OpenTuring.SetTheory.Supported.markedFiniteSupport_defined,
  `OpenTuring.SetTheory.Supported.hasMarkedSupport_defined,
  `OpenTuring.SetTheory.Supported.marked_support_descent,
  `OpenTuring.SetTheory.Supported.liftChainToken_marked_of_prefix,
  `OpenTuring.SetTheory.Supported.LevelChain.lift_marked_penultimate,
  `OpenTuring.SetTheory.Supported.Tower.chain_terminal_marked_support,
  `OpenTuring.SetTheory.Supported.Tower.chain_group_action_at,
  `OpenTuring.SetTheory.Supported.Tower.chain_action_entry_at,
  `OpenTuring.SetTheory.Supported.Tower.chain_formula_action,
  `OpenTuring.SetTheory.Supported.Tower.typed_relation_support,
  `OpenTuring.SetTheory.Supported.chainRaise_defined,
  `OpenTuring.SetTheory.Supported.chainRaise_injective,
  `OpenTuring.SetTheory.Supported.Tower.chainRaise_mem,
  `OpenTuring.SetTheory.Supported.Tower.chainRaise_action_entry,
  `OpenTuring.SetTheory.Supported.Tower.finite_chain_common_support_bound,
  `OpenTuring.SetTheory.Supported.chainTokenMaps_derivativeChain,
  `OpenTuring.SetTheory.Supported.chainTokenMaps_prefixLevels,
  `OpenTuring.SetTheory.Supported.prefixLevels_four,
  `OpenTuring.SetTheory.Supported.Tower.chain_prefix_common_support_bound,
  `OpenTuring.SetTheory.Supported.Tower.chain_initial_common_support_bound,
  `OpenTuring.SetTheory.Supported.Tower.chain_adjacent_membership,
  `OpenTuring.SetTheory.Supported.Tower.chain_supported_members,
  `OpenTuring.SetTheory.Supported.Tower.singleton_graph_edge_image,
  `OpenTuring.SetTheory.Supported.Tower.singleton_graph_unique_preimage_support,
  `OpenTuring.SetTheory.Supported.Tower.restricted_singleton_graph_edge_preserved,
  `OpenTuring.SetTheory.Supported.Tower.restricted_singleton_graph_unique_preimage_support,
  `OpenTuring.SetTheory.Supported.derivativeChain_agrees,
  `OpenTuring.SetTheory.Supported.LevelChain.prefix_value,
  `OpenTuring.SetTheory.Supported.LevelChain.prefix,
  `OpenTuring.SetTheory.Supported.LevelChain.derivative_prefix,
  `OpenTuring.SetTheory.Supported.Tower.chainAction_prefix,
  `OpenTuring.SetTheory.Supported.Tower.chain_support_exists_at,
  `OpenTuring.SetTheory.Supported.Tower.chain_least_support_exists_at,
  `OpenTuring.SetTheory.Supported.Tower.chain_family_closed_support_exists,
  `OpenTuring.SetTheory.Supported.Tower.chainMembers_defined,
  `OpenTuring.SetTheory.Supported.Tower.chainPositionAction_defined,
  `OpenTuring.SetTheory.Supported.Tower.singleton_graph_marked_support_descent,
  `OpenTuring.SetTheory.Supported.Tower.singleton_graph_descent_with_common_frame,
  `OpenTuring.SetTheory.Supported.Tower.consecutive_marked_support_descent,
  `OpenTuring.SetTheory.Supported.Tower.consecutive_rigid_and_bounded,
  `OpenTuring.SetTheory.Supported.Tower.FourLevelFrame.base_defined,
  `OpenTuring.SetTheory.Supported.Tower.FourLevelFrame.paths_defined,
  `OpenTuring.SetTheory.Supported.Tower.FourLevelFrame.Valid.base_spec,
  `OpenTuring.SetTheory.Supported.Tower.FourLevelFrame.Valid.individual,
  `OpenTuring.SetTheory.Supported.Tower.FourLevelFrame.Valid.paths_finite,
  `OpenTuring.SetTheory.Supported.Tower.FourLevelFrame.Valid.rigid_all,
  `OpenTuring.SetTheory.Supported.Tower.FourLevelFrame.Valid.cardLE_of_rigid,
  `OpenTuring.SetTheory.Supported.Tower.FourLevelFrame.valid_encode,
  `OpenTuring.SetTheory.Supported.Tower.FourLevelFrame.prefixContext_eq_encode,
  `OpenTuring.SetTheory.Supported.Tower.FourLevelFrame.prefixContext_action,
  `OpenTuring.SetTheory.Supported.Tower.FourLevelFrame.prefix_rigid_of_marked,
  `OpenTuring.SetTheory.Supported.Tower.FourLevelFrame.prefix_cardLE_of_marked,
  `OpenTuring.SetTheory.Supported.LevelChain.prefix_vector,
  `OpenTuring.SetTheory.Supported.LevelChain.of_vector,
  `OpenTuring.SetTheory.Supported.reversedPosition_defined,
  `OpenTuring.SetTheory.Supported.descending_chain_exists,
  `OpenTuring.SetTheory.Supported.indexSuccessor_value,
  `OpenTuring.SetTheory.Supported.reversed_window_position,
  `OpenTuring.SetTheory.Order.CanonicalEnumeration.finite_domain_constant,
  `OpenTuring.SetTheory.Order.CanonicalEnumeration.finite_domain_bounded,
  `OpenTuring.SetTheory.Order.CanonicalEnumeration.finite_index_bounded]
