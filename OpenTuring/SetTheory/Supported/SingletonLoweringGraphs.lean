module
public import OpenTuring.SetTheory.Supported.SingletonLoweringGeometry
public import OpenTuring.SetTheory.Graphs.Conjugation

/-! Raising a marked closed partial isomorphism produces an actual internal
partial isomorphism at the higher level. Its graph is obtained by ordinary
represented relation conjugation along the path-raising injection. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs

def raiseGraphDef : SetTheorySemisentence 5 :=
  f“out pool old level graph. out = !relationConjugateDef (!raisingMapDef pool old level) graph”

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def raiseGraph (pool old level graph : V) : V :=
  relationConjugate (raisingMap pool old level) graph

theorem raiseGraph_defines : ℒₛₑₜ-function₄[V] (raiseGraph : V → V → V → V → V) via raiseGraphDef :=
  .mk fun v => by
    simp [raiseGraphDef,relationConjugate_defines.iff,raisingMap_defines.iff,raiseGraph]

theorem raiseGraph_defined : ℒₛₑₜ-function₄[V] (raiseGraph : V → V → V → V → V) :=
  raiseGraph_defines.to_definable

theorem raiseGraph_entry {pool old level graph source target : V} :
    (⟨source,target⟩ₖ : V) ∈ raiseGraph pool old level graph ↔
      ∃ a b, TokenAt pool old a ∧ TokenAt pool old b ∧ (⟨a,b⟩ₖ : V) ∈ graph ∧
        source = raiseToken a level ∧ target = raiseToken b level := by
  rw [raiseGraph,relationConjugate_entry]
  simp only [raisingMap_entry]
  constructor
  · exact fun ⟨a,b,⟨aTyped,sourceEq⟩,edge,⟨bTyped,targetEq⟩⟩ =>
      ⟨a,b,aTyped,bTyped,edge,sourceEq,targetEq⟩
  · exact fun ⟨a,b,aTyped,bTyped,edge,sourceEq,targetEq⟩ =>
      ⟨a,b,⟨aTyped,sourceEq⟩,edge,⟨bTyped,targetEq⟩⟩

theorem raiseGraph_readback {pool old level graph source target : V}
    (one : TokenAt pool old source) (two : TokenAt pool old target) (above : old ∈ level) :
    (⟨raiseToken source level,raiseToken target level⟩ₖ : V) ∈ raiseGraph pool old level graph ↔
      (⟨source,target⟩ₖ : V) ∈ graph :=
  relationConjugate_reads (raisingMap_injective above)
    ((raisingMap_entry ..).mpr ⟨one,rfl⟩) ((raisingMap_entry ..).mpr ⟨two,rfl⟩)

theorem raiseGraph_domain {order : DefinableGlobalWellOrder V}
    {pool books old level graph : V} (closed : ClosedPool order pool)
    (index : level ∈ pool) (ordinal : IsOrdinal level) (above : old ∈ level)
    (iso : PartialIso pool books old graph) :
    domain (raiseGraph pool old level graph) = raiseSupport pool old level (domain graph) := by
  apply relationConjugate_domain
  rw [domain_eq_of_mem_function (raisingMap_function closed index ordinal above)]
  exact fun token member => (mem_tokens ..).mpr (iso.targetClosed.1 token member)

theorem raiseGraph_range {order : DefinableGlobalWellOrder V}
    {pool books old level graph : V} (closed : ClosedPool order pool)
    (index : level ∈ pool) (ordinal : IsOrdinal level) (above : old ∈ level)
    (iso : PartialIso pool books old graph) :
    range (raiseGraph pool old level graph) = raiseSupport pool old level (range graph) := by
  apply relationConjugate_range
  rw [domain_eq_of_mem_function (raisingMap_function closed index ordinal above)]
  exact fun token member => (mem_tokens ..).mpr (iso.sourceClosed.1 token member)

theorem PartialIso.raise_marked {order : DefinableGlobalWellOrder V}
    {pool books old level graph marker : V} (closed : ClosedPool order pool)
    (oldIndex : old ∈ pool) (index : level ∈ pool) (ordinal : IsOrdinal level)
    (proper : old ≠ 0) (above : old ∈ level) (iso : PartialIso pool books old graph)
    (marked : ∀ token ∈ domain graph, Marked marker token) :
    PartialIso pool books level (raiseGraph pool old level graph) := by
  have embedding := IsFunction.of_mem (raisingMap_function closed index ordinal above)
  have injection := raisingMap_injective (pool := pool) above
  have targetMarked : ∀ token ∈ range graph, Marked marker token := by
    intro target member
    obtain ⟨source,edge⟩ := mem_range_iff.mp member
    exact iso.marked edge (marked source (mem_domain_of_kpair_mem edge))
  refine ⟨relationConjugate_function embedding injection iso.function,
    relationConjugate_injective embedding injection iso.injective,?_,?_,?_,?_⟩
  · rw [raiseGraph_domain closed index ordinal above iso]
    exact iso.sourceClosed.raise_marked closed oldIndex index ordinal proper above marked
  · rw [raiseGraph_range closed index ordinal above iso]
    exact iso.targetClosed.raise_marked closed oldIndex index ordinal proper above targetMarked
  · intro source target entry
    obtain ⟨a,b,aTyped,bTyped,edge,rfl,rfl⟩ := raiseGraph_entry.mp entry
    have aMarked := marked a (mem_domain_of_kpair_mem edge)
    have bMarked := targetMarked b (mem_range_of_kpair_mem edge)
    have aColours := marked_colours_raise_iff (books := books) closed index ordinal proper above aTyped aMarked
    have bColours := marked_colours_raise_iff (books := books) closed index ordinal proper above bTyped bMarked
    refine ⟨?_,?_,aColours.trans ((iso.colours edge).trans bColours.symm),?_⟩
    · simp only [raiseToken_path,iso.paths edge]
    · simpa only [raiseToken_vertex] using iso.atoms edge
    · intro coloured
      have oldColoured := aColours.mp coloured
      have oldTarget := (iso.colours edge).mp oldColoured
      have raisedTarget := bColours.mpr oldTarget
      have data := (iso.data a b edge).2.2.2 oldColoured
      refine ⟨?_,?_,?_⟩
      · simpa only [colourSource_raise] using data.1
      · simpa only [colourCode_raise] using data.2.1
      · have one := oldColoured.coordinates_raise closed oldIndex index ordinal above
        have two := oldTarget.coordinates_raise closed oldIndex index ordinal above
        have mapped := data.2.2
        refine ⟨(coloured.coordinates_typed closed index).sequence,
          (raisedTarget.coordinates_typed closed index).sequence,
          one.1.trans (mapped.2.2.1.trans two.1.symm),?_⟩
        intro i member
        have available := one.1 ▸ member
        have targetAvailable := mapped.2.2.1 ▸ available
        rw [one.2 i available,two.2 i targetAvailable]
        exact (raiseGraph_readback (iso.source_type (mapped.2.2.2 i available))
          (iso.target_type (mapped.2.2.2 i available)) above).mpr (mapped.2.2.2 i available)
  · intro a b x y first second
    obtain ⟨a',x',aTyped,xTyped,one,rfl,rfl⟩ := raiseGraph_entry.mp first
    obtain ⟨b',y',bTyped,yTyped,two,rfl,rfl⟩ := raiseGraph_entry.mp second
    exact (raiseToken_incidence aTyped bTyped above).trans
      ((iso.incidence a' b' x' y' one two).trans (raiseToken_incidence xTyped yTyped above).symm)

end OpenTuring.SetTheory.Supported
