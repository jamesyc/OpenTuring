module
public import OpenTuring.SetTheory.Supported.PartialIsomorphisms
public import OpenTuring.SetTheory.Order.ClosedPoolGraphs

/-! Exact incidence requirements transported by an internal partial
isomorphism.  Every positive, negative, and freshness set is represented. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem TokenAt.eq_of_vertex_path {pool level first second : V}
    (one : TokenAt pool level first) (two : TokenAt pool level second)
    (vertices : tokenVertex first = tokenVertex second) (paths : tokenPath first = tokenPath second) :
    first = second := one.1.trans ((congrArg₂ kpair vertices paths).trans two.1.symm)

theorem PartialIso.labels {pool books level graph source target : V} (iso : PartialIso pool books level graph)
    (entry : (⟨source, target⟩ₖ : V) ∈ graph) :
    Pool.IsLabel (tokenVertex source) ↔ Pool.IsLabel (tokenVertex target) := by
  constructor
  · intro label
    rcases (iso.target_type entry).sort with atom | label
    · exact (Pool.atom_not_label ((iso.atoms entry).mpr atom) label).elim
    · exact label
  · intro label
    rcases (iso.source_type entry).sort with atom | label
    · exact (Pool.atom_not_label ((iso.atoms entry).mp atom) label).elim
    · exact label

theorem tokenVertex_defined : ℒₛₑₜ-function₁[V] (tokenVertex : V → V) := by
  unfold tokenVertex
  definability

noncomputable def vertexSet (S : V) : V := repl tokenVertex tokenVertex_defined S

theorem mem_vertexSet (S vertex : V) : vertex ∈ vertexSet S ↔ ∃ token ∈ S, vertex = tokenVertex token :=
  repl_spec _

theorem vertexSet_in_pool {order : DefinableGlobalWellOrder V} {pool level S : V}
    (closed : ClosedPool order pool) (inside : S ∈ pool) (typed : ∀ token ∈ S, TokenAt pool level token) :
    vertexSet S ∈ pool :=
  closed.replacement inside tokenVertex tokenVertex_defined (fun token member => (typed token member).vertex_in)

noncomputable def boundaryVertices (graph : V) (P : V → Prop) (defined : ℒₛₑₜ-predicate[V] P) : V :=
  vertexSet (sep (range graph) (fun target => ∃ source, (⟨source, target⟩ₖ : V) ∈ graph ∧ P source)
    (by let _ := defined; definability))

theorem mem_boundaryVertices (graph : V) (P : V → Prop) (defined : ℒₛₑₜ-predicate[V] P) (vertex : V) :
    vertex ∈ boundaryVertices graph P defined ↔
      ∃ source target, (⟨source, target⟩ₖ : V) ∈ graph ∧ P source ∧ vertex = tokenVertex target := by
  rw [boundaryVertices, mem_vertexSet]
  constructor
  · rintro ⟨target, member, same⟩
    obtain ⟨_, source, edge, holds⟩ := mem_sep_iff.mp member
    exact ⟨source, target, edge, holds, same⟩
  · rintro ⟨source, target, edge, holds, same⟩
    exact ⟨target, mem_sep_iff.mpr ⟨mem_range_of_kpair_mem edge, source, edge, holds⟩, same⟩

theorem boundaryVertices_subset (graph : V) (P : V → Prop) (defined : ℒₛₑₜ-predicate[V] P) :
    boundaryVertices graph P defined ⊆ vertexSet (range graph) := by
  intro vertex member
  obtain ⟨source, target, edge, _, same⟩ := (mem_boundaryVertices graph P defined vertex).mp member
  exact (mem_vertexSet (range graph) vertex).mpr ⟨target, mem_range_of_kpair_mem edge, same⟩

theorem boundaryVertices_in_bound {order : DefinableGlobalWellOrder V} {small graph : V}
    (closed : ClosedPool order small) (verticesIn : vertexSet (range graph) ∈ small)
    (P : V → Prop) (defined : ℒₛₑₜ-predicate[V] P) : boundaryVertices graph P defined ∈ small :=
  closed.subsets _ verticesIn _ (boundaryVertices_subset graph P defined)

theorem boundaryVertices_in_pool {order : DefinableGlobalWellOrder V} {pool books level graph : V}
    (closed : ClosedPool order pool) (inside : graph ∈ pool) (iso : PartialIso pool books level graph)
    (P : V → Prop) (defined : ℒₛₑₜ-predicate[V] P) : boundaryVertices graph P defined ∈ pool := by
  apply vertexSet_in_pool closed (closed.subsets _ (closed.graphRange inside) _ (fun _ member => (mem_sep_iff.mp member).1))
  intro token member
  exact iso.targetClosed.1 token (mem_sep_iff.mp member).1

theorem boundaryVertices_read {pool books level graph path source target : V}
    (iso : PartialIso pool books level graph) (P : V → Prop) (defined : ℒₛₑₜ-predicate[V] P)
    (samePath : ∀ token, P token → tokenPath token = path)
    (entry : (⟨source, target⟩ₖ : V) ∈ graph) (sourcePath : tokenPath source = path) :
    tokenVertex target ∈ boundaryVertices graph P defined ↔ P source := by
  rw [mem_boundaryVertices]
  constructor
  · rintro ⟨other, image, otherEdge, holds, vertices⟩
    have paths : tokenPath target = tokenPath image :=
      (iso.paths entry).symm.trans (sourcePath.trans ((samePath other holds).symm.trans (iso.paths otherEdge)))
    have targets := (iso.target_type entry).eq_of_vertex_path (iso.target_type otherEdge) vertices paths
    have sources := iso.injective source other target entry (targets.symm ▸ otherEdge)
    exact sources.symm ▸ holds
  · exact fun holds => ⟨source, target, entry, holds, rfl⟩

theorem boundaryVertices_disjoint {pool books level graph path : V} (iso : PartialIso pool books level graph)
    (P Q : V → Prop) (pDefined : ℒₛₑₜ-predicate[V] P) (qDefined : ℒₛₑₜ-predicate[V] Q)
    (pPath : ∀ token, P token → tokenPath token = path)
    (qPath : ∀ token, Q token → tokenPath token = path) (disjoint : ∀ token, P token → Q token → False) :
    ∀ vertex ∈ boundaryVertices graph P pDefined, vertex ∉ boundaryVertices graph Q qDefined := by
  intro vertex pMember qMember
  obtain ⟨source, target, edge, holds, rfl⟩ := (mem_boundaryVertices graph P pDefined vertex).mp pMember
  exact disjoint source holds ((boundaryVertices_read iso Q qDefined qPath edge (pPath source holds)).mp qMember)

end OpenTuring.SetTheory.Supported
