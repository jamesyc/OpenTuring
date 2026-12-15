module
public import OpenTuring.SetTheory.Supported.TowerChainSupports
public import OpenTuring.SetTheory.Supported.DerivativeChainMarkers
public import OpenTuring.SetTheory.Supported.RigidityDescent

/-! Marked terminal supports for a nontrivial represented derivative
chain. Lifting a support from its final proper level creates a marker at
the penultimate level. Taking the actual finite token closure preserves
that marker, including the earlier path point required for labels. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem liftChainToken_marked_of_prefix {pool level levels count token marker : V}
    (typed : TokenAt pool level token) (proper : level ≠ 0)
    (below : level ∈ marker) (inPrefix : marker ∈ image levels count) :
    Marked marker (liftChainToken levels count token) := by
  simp only [liftChainToken, Marked, mergeToken_path, mergeToken_vertex]
  exact ⟨mem_union_iff.mpr (.inr inPrefix), fun _ =>
    ⟨level, mem_union_iff.mpr (.inl (typed.path.type_member proper)), below⟩⟩

theorem LevelChain.lift_marked_penultimate {pool levels last points : V}
    (chain : LevelChain pool levels (succ last))
    (proper : znth levels (succ last) ≠ 0) :
    ∀ token ∈ liftChainSupport pool levels (succ last) points,
      Marked (znth levels last) token := by
  have position : last ∈ lh levels :=
    chain.length.symm ▸ mem_succ_iff.mpr (.inr (mem_succ_self last))
  have inPrefix : znth levels last ∈ image levels (succ last) :=
    mem_relationImage.mpr ⟨last, mem_succ_self last, chain.sequence.znth position⟩
  intro token member
  obtain ⟨source, _, typed, rfl⟩ := (liftChainSupport_member ..).mp member
  exact liftChainToken_marked_of_prefix typed proper
    (chain.descends last (mem_succ_self last)) inPrefix

namespace Tower
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)

theorem chain_terminal_marked_support {levels last object : V}
    (chain : LevelChain (pool ladder top) levels (succ last))
    (bounded : znth levels (succ last) ∈ succ (top : V))
    (proper : znth levels (succ last) ≠ 0)
    (member : object ∈ value (types ladder top) (znth levels (succ last))) :
    ∃ support ∈ pool ladder top,
      MarkedFiniteSupport (pool ladder top) (books ladder top) (znth levels 0)
        (znth levels last) support ∧
      Supports (automorphisms (pool ladder top) (books ladder top) (znth levels 0))
        (fun graph => chainAction ladder top levels (succ last) graph object = object) support := by
  obtain ⟨points, pointsFinite, pointsTyped, supported⟩ :=
    ((ordinary ladder top bounded proper).supported object member).2
  have liftedFinite := chain.lift_finite (ladder.closed top) pointsFinite pointsTyped
  have liftedTyped := chain.lift_typed (points := points) (ladder.closed top)
  have liftedSupport := chain.supports_lift (ladder.closed top) pointsTyped supported
  have zeroIn : (0 : V) ∈ succ (succ last) := by
    let _ := IsOrdinal.nat (ω_succ_closed chain.natural)
    exact IsOrdinal.empty_mem_iff_nonempty.mpr ⟨succ last, mem_succ_self (succ last)⟩
  obtain ⟨support, supportFinite, generated, supportIn⟩ := tokenClosure_exists (ladder.closed top)
    (chain.indices 0 zeroIn).2 (books ladder top) liftedFinite liftedTyped
  exact ⟨support, supportIn, ⟨generated.1, supportFinite,
    tokenClosure_marked (ladder.closed top) (chain.indices 0 zeroIn).2 (books ladder top)
      liftedFinite liftedTyped generated (chain.lift_marked_penultimate proper)⟩,
    liftedSupport.mono generated.2.1⟩

end Tower
end OpenTuring.SetTheory.Supported
