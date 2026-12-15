module
public import OpenTuring.SetTheory.Supported.RelationTransport
public import OpenTuring.SetTheory.Supported.TypedOperationActions

/-! Adjacent membership along represented derivative chains. A support of
an upper object therefore stabilizes its actual lower member set, which
is the setwise support used in finite-frame rigidity. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported.Tower
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)

theorem chain_adjacent_membership {levels count lower upper graph member object : V}
    (chain : LevelChain (pool ladder top) levels count)
    (lowerIn : lower ∈ succ count) (upperIn : upper ∈ succ count)
    (adjacent : lower = succ upper)
    (lowerBounded : znth levels lower ∈ succ (top : V))
    (upperBounded : znth levels upper ∈ succ (top : V))
    (lowerProper : znth levels lower ≠ 0) (upperProper : znth levels upper ≠ 0)
    (graphIn : graph ∈ automorphisms (pool ladder top) (books ladder top) (znth levels 0))
    (memberType : member ∈ value (types ladder top) (znth levels lower))
    (objectType : object ∈ value (types ladder top) (znth levels upper)) :
    member ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top)
        object (znth levels lower) ↔
      chainAction ladder top levels lower graph member ∈
        objectExtension (pool ladder top) (books ladder top) (decoders ladder top)
          (chainAction ladder top levels upper graph object) (znth levels lower) := by
  have natural : upper ∈ (ω : V) :=
    IsTransitive.ω.transitive _ (ω_succ_closed chain.natural) _ upperIn
  have below : znth levels lower ∈ znth levels upper := by
    rw [adjacent]
    exact chain.descends _ (chain.index_previous (adjacent ▸ lowerIn))
  have derivativeIn := (mem_automorphisms ..).mpr
    (chain.derivative_automorphism (ladder.closed top) ((mem_automorphisms ..).mp graphIn) upper upperIn)
  have lowerEdge := chain_action_entry_at ladder top chain lowerIn lowerBounded lowerProper graphIn memberType
  have upperEdge := chain_action_entry_at ladder top chain upperIn upperBounded upperProper graphIn objectType
  have derivative : derivativeChain (pool ladder top) levels graph lower =
      Supported.derivative (pool ladder top) (znth levels lower) (znth levels upper)
        (derivativeChain (pool ladder top) levels graph upper) := by
    rw [adjacent, derivativeChain_succ _ _ _ natural]
  rw [derivative] at lowerEdge
  exact TypedOperations.adjacent_action_membership ladder top upperBounded lowerProper below
    derivativeIn lowerEdge upperEdge

theorem chain_supported_members {levels count lower upper object support : V}
    (chain : LevelChain (pool ladder top) levels count)
    (lowerIn : lower ∈ succ count) (upperIn : upper ∈ succ count)
    (adjacent : lower = succ upper)
    (lowerBounded : znth levels lower ∈ succ (top : V))
    (upperBounded : znth levels upper ∈ succ (top : V))
    (lowerProper : znth levels lower ≠ 0) (upperProper : znth levels upper ≠ 0)
    (objectType : object ∈ value (types ladder top) (znth levels upper))
    (supported : Supports (automorphisms (pool ladder top) (books ladder top) (znth levels 0))
      (fun graph => chainAction ladder top levels upper graph object = object) support) :
    ∀ graph ∈ automorphisms (pool ladder top) (books ladder top) (znth levels 0),
      Fixes graph support →
      ∀ member ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top)
        object (znth levels lower),
      chainAction ladder top levels lower graph member ∈
        objectExtension (pool ladder top) (books ladder top) (decoders ladder top)
          object (znth levels lower) := by
  have below : znth levels lower ∈ znth levels upper := by
    rw [adjacent]
    exact chain.descends _ (chain.index_previous (adjacent ▸ lowerIn))
  intro graph graphIn fixed member memberIn
  have memberType := extension_typed ladder top upperBounded upperProper lowerProper below objectType member memberIn
  have moved := (chain_adjacent_membership ladder top chain lowerIn upperIn adjacent
    lowerBounded upperBounded lowerProper upperProper graphIn memberType objectType).mp memberIn
  rw [supported graph graphIn fixed] at moved
  exact moved

end OpenTuring.SetTheory.Supported.Tower
