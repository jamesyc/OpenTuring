module
public import OpenTuring.SetTheory.Supported.FiniteChainEmbeddings
public import OpenTuring.SetTheory.Supported.TowerSupportBounds
public import OpenTuring.SetTheory.Graphs.CardinalOperations

/-! A common-support bound for lower sorts acted on through a fixed finite
chain. The iterated singleton embedding preserves the common support and
is an actual definable injection; the top-stage pattern bound then applies. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported.Tower
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)

theorem finite_chain_common_support_bound {n : Nat} (levels : Fin (n + 1) → V)
    (bounded : ∀ i, levels i ∈ succ (top : V)) (proper : ∀ i, levels i ≠ 0)
    (increases : ∀ i : Fin n, levels i.castSucc ∈ levels i.succ)
    (sort : Fin (n + 1)) {source support : V}
    (typed : source ⊆ value (types ladder top) (levels sort))
    (finite : InternallyFinite support)
    (supportType : support ⊆ tokens (pool ladder top) (levels (Fin.last n)))
    (supported : ∀ object ∈ source,
      Supports (automorphisms (pool ladder top) (books ladder top) (levels (Fin.last n)))
        (fun graph => preobjectAct (maps ladder top (levels sort))
          (chainTokenMaps (pool ladder top) levels graph sort) object = object) support) :
    source ≤# ladder.level (succ (levels (Fin.last n))) := by
  let raised := repl (chainRaise levels sort) (chainRaise_defined levels sort) source
  have raisedTyped : raised ⊆ value (types ladder top) (levels (Fin.last n)) := by
    intro object member
    obtain ⟨original, originalIn, rfl⟩ := (repl_spec (chainRaise_defined levels sort)).mp member
    exact chainRaise_mem ladder top levels bounded proper increases sort (typed original originalIn)
  have injection : source ≤# raised := cardLE_of_definable (chainRaise levels sort)
    (chainRaise_defined levels sort)
    (fun object member => (repl_spec (chainRaise_defined levels sort)).mpr ⟨object, member, rfl⟩)
    (fun _ _ _ _ equal => chainRaise_injective levels sort equal)
  apply injection.trans
  apply common_support_bound ladder top (bounded (Fin.last n)) (proper (Fin.last n)) raisedTyped finite supportType
  intro object member graph graphIn fixed
  obtain ⟨original, originalIn, rfl⟩ := (repl_spec (chainRaise_defined levels sort)).mp member
  let chain : ProperTypeChain (pool ladder top) levels :=
    ⟨fun i => ⟨index_in_pool ladder top (bounded i), top.succ.ordinal.of_mem (bounded i), proper i⟩,
      increases⟩
  have lowerGraph := chain.token_maps (ladder.closed top) graphIn sort
  have originalEdge := (ordinary ladder top (bounded sort) (proper sort)).action_entries
    _ lowerGraph original (typed original originalIn)
  change (⟨original, preobjectAct (maps ladder top (levels sort))
    (chainTokenMaps (pool ladder top) levels graph sort) original⟩ₖ : V) ∈ _ at originalEdge
  rw [supported original originalIn graph graphIn fixed] at originalEdge
  have raisedEdge := chainRaise_action_entry ladder top levels bounded proper increases sort
    graphIn (typed original originalIn) originalEdge
  have topStage := ordinary ladder top (bounded (Fin.last n)) (proper (Fin.last n))
  have canonical := topStage.action_entries graph graphIn _
    (chainRaise_mem ladder top levels bounded proper increases sort (typed original originalIn))
  let _ := IsFunction.of_mem (topStage.action.permutations graph graphIn).function
  exact IsFunction.unique canonical raisedEdge

end OpenTuring.SetTheory.Supported.Tower
