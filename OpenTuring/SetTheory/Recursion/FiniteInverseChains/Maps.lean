module
public import OpenTuring.SetTheory.Recursion.FiniteInverseChains.Parity

/-! Definable maps of a domain preserve actual internally finite chains
when they preserve inverse steps and terminal states. No global permutation
or external finite enumeration is required. -/
@[expose] public section
namespace OpenTuring.SetTheory.Recursion.FiniteInverseChains

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem Chain.vertex_in {relation : V → V → Prop} {domain : V → Prop}
    (closed : ∀ state next, relation state next → domain next)
    {state count graph : V} (chain : Chain relation state count graph) (typed : domain state)
    {index : V} (inside : index ∈ succ count) : domain (znth graph index) := by
  rcases mem_succ_iff.mp inside with same | earlier
  · simpa only [same,chain.last] using typed
  · exact closed _ _ (chain.steps index earlier)

theorem Chain.map {relation targetRelation : V → V → Prop} {domain : V → Prop}
    (closed : ∀ state next, relation state next → domain next)
    (map : V → V) (defined : ℒₛₑₜ-function₁[V] map)
    (preserves : ∀ state next, domain state → domain next → relation state next →
      targetRelation (map state) (map next))
    (terminal : ∀ state, domain state → (∀ next, ¬relation state next) →
      ∀ next, ¬targetRelation (map state) next)
    {state count graph : V} (chain : Chain relation state count graph) (typed : domain state) :
    ∃ mapped, Chain targetRelation (map state) count mapped := by
  let _ := defined
  obtain ⟨mapped,sequence,length,reads⟩ := sequenceFromFunction
    (IsOrdinal.nat (ω_succ_closed chain.finite)) (fun i => map (znth graph i)) (by definability)
  refine ⟨mapped,chain.finite,sequence,length,?_,?_,?_⟩
  · rw [reads count (mem_succ_self count),chain.last]
  · rw [reads 0 (natural_zero_mem_succ chain.finite)]
    exact terminal _ (chain.vertex_in closed typed (natural_zero_mem_succ chain.finite)) chain.terminal
  · intro i earlier
    have natural := IsTransitive.ω.transitive count chain.finite i earlier
    let _ := IsOrdinal.nat natural
    let _ := IsOrdinal.nat chain.finite
    have nextInside : succ i ∈ succ count :=
      mem_succ_iff.mpr (IsOrdinal.subset_iff.mp (Ordinal.subset_succ_iff.mpr earlier))
    have inside : i ∈ succ count := mem_succ_iff.mpr (Or.inr earlier)
    rw [reads _ nextInside,reads _ inside]
    exact preserves _ _ (chain.vertex_in closed typed nextInside) (chain.vertex_in closed typed inside)
      (chain.steps i earlier)

theorem HasDepth.map {relation targetRelation : V → V → Prop} {domain : V → Prop}
    (closed : ∀ state next, relation state next → domain next)
    (map : V → V) (defined : ℒₛₑₜ-function₁[V] map)
    (preserves : ∀ state next, domain state → domain next → relation state next →
      targetRelation (map state) (map next))
    (terminal : ∀ state, domain state → (∀ next, ¬relation state next) →
      ∀ next, ¬targetRelation (map state) next)
    {state count : V} (chain : HasDepth relation state count) (typed : domain state) :
    HasDepth targetRelation (map state) count := by
  obtain ⟨graph,chain⟩ := chain
  exact chain.map closed map defined preserves terminal typed

theorem depth_map {relation targetRelation : V → V → Prop} {domain : V → Prop}
    (targetDefined : ℒₛₑₜ-relation[V] targetRelation) (functional : Functional targetRelation)
    (closed : ∀ state next, relation state next → domain next)
    (map : V → V) (mapDefined : ℒₛₑₜ-function₁[V] map)
    (preserves : ∀ state next, domain state → domain next → relation state next →
      targetRelation (map state) (map next))
    (terminal : ∀ state, domain state → (∀ next, ¬relation state next) →
      ∀ next, ¬targetRelation (map state) next)
    {state : V} (typed : domain state) (terminating : ∃ count, HasDepth relation state count) :
    depth targetRelation (map state) = depth relation state :=
  depth_of_chain targetDefined functional
    ((depth_spec terminating).map closed map mapDefined preserves terminal typed)

theorem even_map_iff {relation targetRelation : V → V → Prop} {domain : V → Prop}
    (targetDefined : ℒₛₑₜ-relation[V] targetRelation) (functional : Functional targetRelation)
    (closed : ∀ state next, relation state next → domain next)
    (map : V → V) (mapDefined : ℒₛₑₜ-function₁[V] map)
    (preserves : ∀ state next, domain state → domain next → relation state next →
      targetRelation (map state) (map next))
    (terminal : ∀ state, domain state → (∀ next, ¬relation state next) →
      ∀ next, ¬targetRelation (map state) next)
    {state : V} (typed : domain state) (terminating : ∃ count, HasDepth relation state count) :
    Even targetRelation (map state) ↔ Even relation state := by
  rw [Even,Even,depth_map targetDefined functional closed map mapDefined preserves terminal typed terminating]

end OpenTuring.SetTheory.Recursion.FiniteInverseChains
