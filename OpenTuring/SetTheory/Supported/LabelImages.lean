module
public import OpenTuring.SetTheory.Supported.PointExtension
public import OpenTuring.SetTheory.Supported.IncidenceBoundaries
public import OpenTuring.SetTheory.Supported.PoolGenericity
public import OpenTuring.SetTheory.Supported.PoolRestriction

/-! Actual fresh label images with prescribed reservoir and slot.  The
transported incidence boundary is constructed before choosing the code. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

structure LabelImage (pool level graph source reservoir slot excluded target : V) : Prop where
  type : TokenAt pool level target
  label : Pool.IsLabel (tokenVertex target)
  path : tokenPath target = tokenPath source
  reservoir_eq : Pool.reservoir (tokenVertex target) = reservoir
  slot_eq : Pool.slot (tokenVertex target) = slot
  incidence : ∀ old image, (⟨old, image⟩ₖ : V) ∈ graph → (TokenIncidence old source ↔ TokenIncidence image target)
  fresh : target ∉ range graph
  avoids : tokenVertex target ∉ excluded

theorem label_image_exists_in {order : DefinableGlobalWellOrder V}
    {small pool books level graph source reservoir slot excluded forbidden : V}
    (closed : ClosedPool order small) (index : level ∈ small) (included : small ⊆ pool)
    (iso : PartialIso pool books level graph) (verticesIn : vertexSet (range graph) ∈ small) (sourceType : TokenAt pool level source)
    (sourceLabel : Pool.IsLabel (tokenVertex source)) (reservoirIn : reservoir ∈ small)
    (slotIn : slot ∈ small) (excludedIn : excluded ∈ small)
    (forbiddenIn : forbidden ∈ small) (forbiddenAtoms : ∀ vertex ∈ forbidden, Pool.IsAtom vertex)
    (compatible : ∀ old image, (⟨old, image⟩ₖ : V) ∈ graph →
      TokenIncidence old source → tokenVertex image ∉ forbidden) :
    ∃ target ∈ small, LabelImage pool level graph source reservoir slot excluded target ∧
      ∀ vertex ∈ forbidden, ¬ Pool.Incidence vertex (tokenVertex target) := by
  let positive (t : V) := TokenIncidence t source
  let negative (t : V) := tokenPath t = tokenPath source ∧
    Pool.IsAtom (tokenVertex t) ∧ ¬TokenIncidence t source
  have positiveDefined : ℒₛₑₜ-predicate[V] positive := by
    let _ := tokenIncidence_defined (V := V)
    unfold positive
    definability
  have negativeDefined : ℒₛₑₜ-predicate[V] negative := by
    let _ := tokenIncidence_defined (V := V)
    let _ := Pool.isAtom_defined (V := V)
    unfold negative tokenPath tokenVertex
    definability
  let p := boundaryVertices graph positive positiveDefined
  let n := boundaryVertices graph negative negativeDefined
  let oldVertices := vertexSet (range graph)
  have positivePath : ∀ t, positive t → tokenPath t = tokenPath source := fun _ h => h.1
  have negativePath : ∀ t, negative t → tokenPath t = tokenPath source := fun _ h => h.1
  have disjoint : ∀ vertex ∈ p, vertex ∉ n :=
    boundaryVertices_disjoint iso positive negative positiveDefined negativeDefined positivePath negativePath
      (fun _ hit miss => miss.2.2 hit)
  have negativeAtoms : ∀ vertex ∈ n, Pool.IsAtom vertex := by
    intro vertex member
    obtain ⟨old, image, entry, misses, rfl⟩ :=
      (mem_boundaryVertices graph negative negativeDefined vertex).mp member
    exact (iso.atoms entry).mp misses.2.1
  have combinedDisjoint : ∀ vertex ∈ p, vertex ∉ n ∪ forbidden := by
    intro vertex member other
    rcases mem_union_iff.mp other with old | extra
    · exact disjoint vertex member old
    · obtain ⟨a, b, entry, positiveEdge, rfl⟩ :=
        (mem_boundaryVertices graph positive positiveDefined vertex).mp member
      exact compatible a b entry positiveEdge extra
  have combinedAtoms : ∀ vertex ∈ n ∪ forbidden, Pool.IsAtom vertex := by
    intro vertex member
    rcases mem_union_iff.mp member with old | extra
    · exact negativeAtoms vertex old
    · exact forbiddenAtoms vertex extra
  obtain ⟨vertex, labelMember, readsReservoir, readsSlot, positiveEdges, negativeEdges, fresh⟩ :=
    Pool.generic_label closed (subset_refl small) reservoirIn slotIn
      (boundaryVertices_in_bound closed verticesIn positive positiveDefined)
      (closed.union (boundaryVertices_in_bound closed verticesIn negative negativeDefined) forbiddenIn)
      (closed.union verticesIn excludedIn) combinedDisjoint combinedAtoms
  have vertexIn := ((Pool.mem_labels small vertex).mp labelMember).1
  have label := ((Pool.mem_labels small vertex).mp labelMember).2
  let target : V := ⟨vertex, tokenPath source⟩ₖ
  have targetVertex : tokenVertex target = vertex := tokenVertex_pair ..
  have targetPath : tokenPath target = tokenPath source := tokenPath_pair ..
  have targetSmall : TokenAt small level target := TokenAt.code closed index vertexIn sourceType.path
    (.inr label) (fun zero => (sourceType.label_proper sourceLabel zero).elim)
  have targetType : TokenAt pool level target := targetSmall.mono included
  have targetLabel : Pool.IsLabel (tokenVertex target) := targetVertex.symm ▸ label
  refine ⟨target, targetSmall.in_closedPool closed,
    ⟨targetType, targetLabel, targetPath, targetVertex.symm ▸ readsReservoir, targetVertex.symm ▸ readsSlot, ?_, ?_, ?_⟩, ?_⟩
  · intro old image entry
    constructor
    · intro edge
      have inPositive : tokenVertex image ∈ p :=
        (mem_boundaryVertices graph positive positiveDefined _).mpr ⟨old, image, entry, edge, rfl⟩
      refine ⟨(iso.paths entry).symm.trans (edge.1.trans targetPath.symm),
        (iso.atoms entry).mp edge.2.1, targetLabel, ?_⟩
      rw [targetVertex]
      exact positiveEdges _ inPositive
    · intro edge
      have oldPath : tokenPath old = tokenPath source := (iso.paths entry).trans (edge.1.trans targetPath)
      have oldAtom := (iso.atoms entry).mpr edge.2.1
      by_contra missed
      have inNegative : tokenVertex image ∈ n :=
        (mem_boundaryVertices graph negative negativeDefined _).mpr
          ⟨old, image, entry, ⟨oldPath, oldAtom, missed⟩, rfl⟩
      have forbidden := negativeEdges _ (mem_union_iff.mpr (.inl inNegative))
      rw [← targetVertex] at forbidden
      exact forbidden edge.2.2.2
  · intro member
    exact fresh (mem_union_iff.mpr (.inl
      ((mem_vertexSet (range graph) vertex).mpr ⟨target, member, targetVertex.symm⟩)))
  · intro member
    exact fresh (mem_union_iff.mpr (.inr (targetVertex ▸ member)))
  · intro other member
    rw [targetVertex]
    exact negativeEdges other (mem_union_iff.mpr (.inr member))

theorem label_image_exists_avoiding {order : DefinableGlobalWellOrder V}
    {pool books level graph source reservoir slot excluded forbidden : V}
    (closed : ClosedPool order pool) (index : level ∈ pool) (graphIn : graph ∈ pool)
    (iso : PartialIso pool books level graph) (sourceType : TokenAt pool level source)
    (sourceLabel : Pool.IsLabel (tokenVertex source)) (reservoirIn : reservoir ∈ pool)
    (slotIn : slot ∈ pool) (excludedIn : excluded ∈ pool)
    (forbiddenIn : forbidden ∈ pool) (forbiddenAtoms : ∀ vertex ∈ forbidden, Pool.IsAtom vertex)
    (compatible : ∀ old image, (⟨old, image⟩ₖ : V) ∈ graph →
      TokenIncidence old source → tokenVertex image ∉ forbidden) :
    ∃ target ∈ pool, LabelImage pool level graph source reservoir slot excluded target ∧
      ∀ vertex ∈ forbidden, ¬ Pool.Incidence vertex (tokenVertex target) :=
  label_image_exists_in closed index (subset_refl pool) iso
    (vertexSet_in_pool closed (closed.graphRange graphIn) iso.targetClosed.1)
    sourceType sourceLabel reservoirIn slotIn excludedIn forbiddenIn forbiddenAtoms compatible

theorem label_image_exists {order : DefinableGlobalWellOrder V}
    {pool books level graph source reservoir slot excluded : V}
    (closed : ClosedPool order pool) (index : level ∈ pool) (graphIn : graph ∈ pool)
    (iso : PartialIso pool books level graph) (sourceType : TokenAt pool level source)
    (sourceLabel : Pool.IsLabel (tokenVertex source)) (reservoirIn : reservoir ∈ pool)
    (slotIn : slot ∈ pool) (excludedIn : excluded ∈ pool) :
    ∃ target ∈ pool, LabelImage pool level graph source reservoir slot excluded target := by
  obtain ⟨target, targetIn, image, _⟩ := label_image_exists_avoiding closed index graphIn iso
    sourceType sourceLabel reservoirIn slotIn excludedIn closed.empty
    (fun _ member => (not_mem_empty member).elim) (fun _ _ _ _ member => not_mem_empty member)
  exact ⟨target, targetIn, image⟩

end OpenTuring.SetTheory.Supported
