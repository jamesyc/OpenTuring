module
public import OpenTuring.SetTheory.Supported.PointExtension
public import OpenTuring.SetTheory.Supported.IncidenceBoundaries
public import OpenTuring.SetTheory.Supported.PoolGenericity
public import OpenTuring.SetTheory.Supported.PoolRestriction

/-! An atom can be added to any closed represented partial map in a
closed pool.  Its exact incidence requirements and freshness exclusions
are constructed as internal sets before the fresh atom is chosen. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem atom_match_exists_in {order : DefinableGlobalWellOrder V} {small pool books level graph source excluded forbidden : V}
    (closed : ClosedPool order small) (index : level ∈ small) (included : small ⊆ pool)
    (iso : PartialIso pool books level graph) (verticesIn : vertexSet (range graph) ∈ small) (sourceType : TokenAt pool level source)
    (sourceAtom : Pool.IsAtom (tokenVertex source)) (excludedIn : excluded ∈ small)
    (forbiddenIn : forbidden ∈ small) (forbiddenLabels : ∀ vertex ∈ forbidden, Pool.IsLabel vertex)
    (compatible : ∀ old image, (⟨old, image⟩ₖ : V) ∈ graph →
      TokenIncidence source old → tokenVertex image ∉ forbidden) :
    ∃ target ∈ small, PointMatch pool books level graph source target ∧ target ∉ range graph ∧
      tokenVertex target ∉ excluded ∧
      ∀ vertex ∈ forbidden, ¬ Pool.Incidence (tokenVertex target) vertex := by
  let positive (t : V) := TokenIncidence source t
  let negative (t : V) := tokenPath t = tokenPath source ∧
    Pool.IsLabel (tokenVertex t) ∧ ¬TokenIncidence source t
  have positiveDefined : ℒₛₑₜ-predicate[V] positive := by
    let _ := tokenIncidence_defined (V := V)
    unfold positive
    definability
  have negativeDefined : ℒₛₑₜ-predicate[V] negative := by
    let _ := tokenIncidence_defined (V := V)
    let _ := Pool.isLabel_defined (V := V)
    unfold negative tokenPath tokenVertex
    definability
  let p := boundaryVertices graph positive positiveDefined
  let n := boundaryVertices graph negative negativeDefined
  let oldVertices := vertexSet (range graph)
  let avoid := oldVertices ∪ excluded
  have positivePath : ∀ t, positive t → tokenPath t = tokenPath source := fun _ h => h.1.symm
  have negativePath : ∀ t, negative t → tokenPath t = tokenPath source := fun _ h => h.1
  have disjoint : ∀ vertex ∈ p, vertex ∉ n :=
    boundaryVertices_disjoint iso positive negative positiveDefined negativeDefined positivePath negativePath
      (fun _ hit miss => miss.2.2 hit)
  have negativeLabels : ∀ vertex ∈ n, Pool.IsLabel vertex := by
    intro vertex member
    obtain ⟨old, image, entry, misses, rfl⟩ :=
      (mem_boundaryVertices graph negative negativeDefined vertex).mp member
    exact (iso.labels entry).mp misses.2.1
  have combinedDisjoint : ∀ vertex ∈ p, vertex ∉ n ∪ forbidden := by
    intro vertex member other
    rcases mem_union_iff.mp other with old | extra
    · exact disjoint vertex member old
    · obtain ⟨a, b, entry, positiveEdge, rfl⟩ :=
        (mem_boundaryVertices graph positive positiveDefined vertex).mp member
      exact compatible a b entry positiveEdge extra
  have combinedLabels : ∀ vertex ∈ n ∪ forbidden, Pool.IsLabel vertex := by
    intro vertex member
    rcases mem_union_iff.mp member with old | extra
    · exact negativeLabels vertex old
    · exact forbiddenLabels vertex extra
  obtain ⟨vertex, atomMember, positiveEdges, negativeEdges, fresh⟩ := Pool.generic_atom closed (subset_refl small)
    (boundaryVertices_in_bound closed verticesIn positive positiveDefined)
    (closed.union (boundaryVertices_in_bound closed verticesIn negative negativeDefined) forbiddenIn)
    (closed.union verticesIn excludedIn) combinedDisjoint combinedLabels
  have vertexIn := ((Pool.mem_atoms small vertex).mp atomMember).1
  have atom := ((Pool.mem_atoms small vertex).mp atomMember).2
  let target : V := ⟨vertex, tokenPath source⟩ₖ
  have targetVertex : tokenVertex target = vertex := tokenVertex_pair ..
  have targetPath : tokenPath target = tokenPath source := tokenPath_pair ..
  have targetSmall : TokenAt small level target :=
    TokenAt.code closed index vertexIn sourceType.path (.inl atom) (fun _ => atom)
  have targetType : TokenAt pool level target := targetSmall.mono included
  have targetAtom : Pool.IsAtom (tokenVertex target) := targetVertex.symm ▸ atom
  refine ⟨target, targetSmall.in_closedPool closed, ?_, ?_, ?_, ?_⟩
  · refine ⟨sourceType, targetType, targetPath.symm, iff_of_true sourceAtom targetAtom,
      iff_of_false (atom_uncoloured sourceAtom) (atom_uncoloured targetAtom),
      fun coloured => (atom_uncoloured sourceAtom coloured).elim, ?_, ?_⟩
    · intro old image entry
      constructor
      · intro edge
        have inPositive : tokenVertex image ∈ p :=
          (mem_boundaryVertices graph positive positiveDefined _).mpr ⟨old, image, entry, edge, rfl⟩
        refine ⟨targetPath.trans (edge.1.trans (iso.paths entry)), targetAtom,
          (iso.labels entry).mp edge.2.2.1, ?_⟩
        rw [targetVertex]
        exact positiveEdges _ inPositive
      · intro edge
        have oldPath : tokenPath old = tokenPath source := (iso.paths entry).trans (edge.1.symm.trans targetPath)
        have oldLabel := (iso.labels entry).mpr edge.2.2.1
        by_contra missed
        have inNegative : tokenVertex image ∈ n :=
          (mem_boundaryVertices graph negative negativeDefined _).mpr
            ⟨old, image, entry, ⟨oldPath, oldLabel, missed⟩, rfl⟩
        have forbidden := negativeEdges _ (mem_union_iff.mpr (.inl inNegative))
        rw [← targetVertex] at forbidden
        exact forbidden edge.2.2.2
    · intro old image _
      exact iff_of_false (fun edge => Pool.atom_not_label sourceAtom edge.2.2.1)
        (fun edge => Pool.atom_not_label targetAtom edge.2.2.1)
  · intro member
    apply fresh
    apply mem_union_iff.mpr
    apply Or.inl
    exact (mem_vertexSet (range graph) vertex).mpr ⟨target, member, targetVertex.symm⟩
  · intro member
    exact fresh (mem_union_iff.mpr (.inr (targetVertex ▸ member)))
  · intro other member
    rw [targetVertex]
    exact negativeEdges other (mem_union_iff.mpr (.inr member))

theorem atom_match_exists_avoiding {order : DefinableGlobalWellOrder V} {pool books level graph source excluded forbidden : V}
    (closed : ClosedPool order pool) (index : level ∈ pool) (graphIn : graph ∈ pool)
    (iso : PartialIso pool books level graph) (sourceType : TokenAt pool level source)
    (sourceAtom : Pool.IsAtom (tokenVertex source)) (excludedIn : excluded ∈ pool)
    (forbiddenIn : forbidden ∈ pool) (forbiddenLabels : ∀ vertex ∈ forbidden, Pool.IsLabel vertex)
    (compatible : ∀ old image, (⟨old, image⟩ₖ : V) ∈ graph →
      TokenIncidence source old → tokenVertex image ∉ forbidden) :
    ∃ target ∈ pool, PointMatch pool books level graph source target ∧ target ∉ range graph ∧
      tokenVertex target ∉ excluded ∧
      ∀ vertex ∈ forbidden, ¬ Pool.Incidence (tokenVertex target) vertex :=
  atom_match_exists_in closed index (subset_refl pool) iso
    (vertexSet_in_pool closed (closed.graphRange graphIn) iso.targetClosed.1)
    sourceType sourceAtom excludedIn forbiddenIn forbiddenLabels compatible

theorem atom_match_exists {order : DefinableGlobalWellOrder V} {pool books level graph source excluded : V}
    (closed : ClosedPool order pool) (index : level ∈ pool) (graphIn : graph ∈ pool)
    (iso : PartialIso pool books level graph) (sourceType : TokenAt pool level source)
    (sourceAtom : Pool.IsAtom (tokenVertex source)) (excludedIn : excluded ∈ pool) :
    ∃ target ∈ pool, PointMatch pool books level graph source target ∧ target ∉ range graph ∧
      tokenVertex target ∉ excluded := by
  obtain ⟨target, targetIn, matched, fresh, avoids, _⟩ :=
    atom_match_exists_avoiding closed index graphIn iso sourceType sourceAtom excludedIn
      closed.empty (fun _ member => (not_mem_empty member).elim)
      (fun _ _ _ _ member => not_mem_empty member)
  exact ⟨target, targetIn, matched, fresh, avoids⟩

theorem atom_extension_exists {order : DefinableGlobalWellOrder V} {pool books level graph source excluded : V}
    (closed : ClosedPool order pool) (index : level ∈ pool) (graphIn : graph ∈ pool)
    (iso : PartialIso pool books level graph) (sourceType : TokenAt pool level source)
    (sourceAtom : Pool.IsAtom (tokenVertex source)) (sourceNew : source ∉ domain graph)
    (excludedIn : excluded ∈ pool) :
    ∃ target ∈ pool, PartialIso pool books level (insert (⟨source, target⟩ₖ : V) graph) ∧
      insert (⟨source, target⟩ₖ : V) graph ∈ pool ∧ tokenVertex target ∉ excluded := by
  obtain ⟨target, targetIn, matched, fresh, avoids⟩ :=
    atom_match_exists closed index graphIn iso sourceType sourceAtom excludedIn
  exact ⟨target, targetIn, iso.insert matched sourceNew fresh,
    closed.insert graphIn (closed.orderedPair (sourceType.in_closedPool closed) targetIn), avoids⟩

end OpenTuring.SetTheory.Supported
