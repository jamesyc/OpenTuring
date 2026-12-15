module
public import OpenTuring.SetTheory.Supported.TowerChainSupports
public import OpenTuring.SetTheory.Supported.TowerSingletons
public import OpenTuring.SetTheory.Supported.DerivativeChainMarkers

/-! Actual marked supports of singleton objects after an internally finite
derivative chain. The marker is the singleton's own stage, retained through
each path lift and through the closed finite token hull at the top stage. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported.Tower
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)

theorem singleton_chain_marked_support {levels count old object : V}
    (chain : LevelChain (pool ladder top) levels count)
    (bounded : znth levels count ∈ succ (top : V)) (oldProper : old ≠ 0)
    (below : old ∈ znth levels count) (objectIn : object ∈ value (types ladder top) old) :
    ∃ support ∈ pool ladder top,
      ClosedTokens (pool ladder top) (books ladder top) (znth levels 0) support ∧ InternallyFinite support ∧
      (∀ token ∈ support, Marked (znth levels count) token) ∧
      Supports (automorphisms (pool ladder top) (books ladder top) (znth levels 0))
        (fun graph => chainAction ladder top levels count graph (singletonObject old object) =
          singletonObject old object) support := by
  obtain ⟨points, pointsClosed, pointsFinite, pointsMarked, pointsSupport⟩ :=
    singleton_marked_support ladder top bounded oldProper below objectIn
  have pointsTyped : points ⊆ tokens (pool ladder top) (znth levels count) :=
    fun token member => (mem_tokens ..).mpr (pointsClosed.1 token member)
  have liftedFinite := chain.lift_finite (ladder.closed top) pointsFinite pointsTyped
  have liftedTyped := chain.lift_typed (points := points) (ladder.closed top)
  have liftedSupport := chain.supports_lift (ladder.closed top) pointsTyped pointsSupport
  have zeroIn : (0 : V) ∈ succ count := by
    let _ := IsOrdinal.nat (ω_succ_closed chain.natural)
    exact IsOrdinal.empty_mem_iff_nonempty.mpr ⟨count, mem_succ_self count⟩
  obtain ⟨support, supportFinite, generated, supportIn⟩ := tokenClosure_exists (ladder.closed top)
    (chain.indices 0 zeroIn).2 (books ladder top) liftedFinite liftedTyped
  exact ⟨support, supportIn, generated.1, supportFinite,
    tokenClosure_marked (ladder.closed top) (chain.indices 0 zeroIn).2 (books ladder top)
      liftedFinite liftedTyped generated (liftChainSupport_marked pointsMarked),
    liftedSupport.mono generated.2.1⟩

end OpenTuring.SetTheory.Supported.Tower
