module
public import OpenTuring.SetTheory.Supported.DerivativePaths
public import OpenTuring.SetTheory.Supported.AutomorphismOperations

/-! The represented derivative is the pullback of the parent permutation
along path raising. Totality follows by deleting the new largest level from
the image token; no external function is substituted for a host graph. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

def derivativeDef : SetTheorySemisentence 5 :=
  f“out pool old level graph. ∃ points, !tokensDef points pool old ∧
    ∀ edge, edge ∈ out ↔ edge ∈ !prod.dfn points points ∧ ∃ source target,
      edge = !kpair.dfn source target ∧
      !atDef graph (!raiseTokenDef source level) (!raiseTokenDef target level)”

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def derivative (pool old level graph : V) : V :=
  boundedRelationGraph (tokens pool old) (tokens pool old)
    (fun source target => (⟨raiseToken source level,raiseToken target level⟩ₖ : V) ∈ graph)
    (by let _ := raiseToken_defined (V := V); definability)

theorem derivative_entry (pool old level graph source target : V) :
    (⟨source,target⟩ₖ : V) ∈ derivative pool old level graph ↔
      TokenAt pool old source ∧ TokenAt pool old target ∧
        (⟨raiseToken source level,raiseToken target level⟩ₖ : V) ∈ graph := by
  simp only [derivative,boundedRelationGraph_reads,mem_tokens]

theorem derivative_defines :
    ℒₛₑₜ-function₄[V] (derivative : V → V → V → V → V) via derivativeDef :=
  .mk fun v => by
    change derivativeDef.Evalb v ↔ v 0 = derivative (v 1) (v 2) (v 3) (v 4)
    rw [mem_ext_iff]
    simp [derivativeDef,tokensDef_defines.iff,prod.defined.iff,kpair.defined.iff,
      raiseToken_defines.iff,at_defines.iff,derivative,mem_boundedRelationGraph]

theorem derivative_defined : ℒₛₑₜ-function₄[V] (derivative : V → V → V → V → V) :=
  derivative_defines.to_definable

theorem derivative_mem_pair {pool old level graph edge : V}
    (member : edge ∈ derivative pool old level graph) : ∃ source target, edge = (⟨source,target⟩ₖ : V) := by
  obtain ⟨_,source,target,shape,_⟩ := mem_boundedRelationGraph.mp member
  exact ⟨source,target,shape⟩

theorem derivative_reverse (pool old level graph : V) :
    derivative pool old level (reverseGraph graph) = reverseGraph (derivative pool old level graph) := by
  apply mem_ext_iff.mpr
  intro edge
  constructor
  · intro member
    obtain ⟨source,target,rfl⟩ := derivative_mem_pair member
    obtain ⟨sourceTyped,targetTyped,raised⟩ := (derivative_entry ..).mp member
    exact reverseGraph_entry.mpr ((derivative_entry ..).mpr
      ⟨targetTyped,sourceTyped,reverseGraph_entry.mp raised⟩)
  · intro member
    obtain ⟨target,source,rfl,entry⟩ := (mem_reverseGraph _ _).mp member
    obtain ⟨targetTyped,sourceTyped,raised⟩ := (derivative_entry ..).mp entry
    exact (derivative_entry ..).mpr ⟨sourceTyped,targetTyped,reverseGraph_entry.mpr raised⟩

theorem Automorphism.derivative_function {order : DefinableGlobalWellOrder V}
    {pool books old level graph : V} (auto : Automorphism pool books level graph)
    (closed : ClosedPool order pool) (index : level ∈ pool) (ordinal : IsOrdinal level)
    (above : old ∈ level) :
    derivative pool old level graph ∈ tokens pool old ^ tokens pool old := by
  let _ := auto.function
  apply mem_function.intro
  · exact fun _ member => (mem_boundedRelationGraph.mp member).1
  · intro source member
    have sourceTyped := (mem_tokens pool old source).mp member
    have raisedTyped := raiseToken_typed closed sourceTyped ordinal above index
    obtain ⟨target,_,edge⟩ := exists_of_mem_function auto.function_on (raiseToken source level)
      ((mem_tokens pool level _).mpr raisedTyped)
    have targetTyped := auto.target_type edge
    have paths : tokenPath target = insert level (tokenPath source) := by
      simpa only [raiseToken_path] using (auto.paths edge).symm
    have atoms : Pool.IsAtom (tokenVertex source) → Pool.IsAtom (tokenVertex target) := by
      simpa only [raiseToken_vertex] using (auto.atoms edge).mp
    have lowTyped := lowerToken_typed sourceTyped targetTyped above paths atoms
    have proper : level ≠ 0 := fun zero => not_mem_empty (by simpa only [zero,zero_def] using above)
    have recovers := raiseToken_lower targetTyped proper
    have downEdge : (⟨source,lowerToken target level⟩ₖ : V) ∈ derivative pool old level graph :=
      (derivative_entry ..).mpr ⟨sourceTyped,lowTyped,recovers.symm ▸ edge⟩
    refine ⟨lowerToken target level,downEdge,?_⟩
    intro other otherEdge
    obtain ⟨_,otherTyped,otherRaised⟩ := (derivative_entry ..).mp otherEdge
    exact raiseToken_injective otherTyped lowTyped above
      (IsFunction.unique otherRaised ((derivative_entry ..).mp downEdge).2.2)

theorem Automorphism.derivative_injective {pool books old level graph : V}
    (auto : Automorphism pool books level graph) (above : old ∈ level) :
    Injective (derivative pool old level graph) := by
  intro first second target one two
  obtain ⟨firstTyped,_,firstRaised⟩ := (derivative_entry ..).mp one
  obtain ⟨secondTyped,_,secondRaised⟩ := (derivative_entry ..).mp two
  exact raiseToken_injective firstTyped secondTyped above
    (auto.injective _ _ _ firstRaised secondRaised)

theorem Automorphism.derivative_permutation {order : DefinableGlobalWellOrder V}
    {pool books old level graph : V} (auto : Automorphism pool books level graph)
    (closed : ClosedPool order pool) (index : level ∈ pool) (ordinal : IsOrdinal level)
    (above : old ∈ level) : Permutation (tokens pool old) (derivative pool old level graph) := by
  refine ⟨auto.derivative_function closed index ordinal above,auto.derivative_injective above,?_⟩
  have reverseDomain := domain_eq_of_mem_function
    (auto.reverse.derivative_function closed index ordinal above)
  rwa [derivative_reverse,domain_reverseGraph] at reverseDomain

theorem derivative_readback {pool old level graph source target : V}
    (sourceTyped : TokenAt pool old source) (targetTyped : TokenAt pool old target) :
    (⟨source,target⟩ₖ : V) ∈ derivative pool old level graph ↔
      (⟨raiseToken source level,raiseToken target level⟩ₖ : V) ∈ graph := by
  simp only [derivative_entry,sourceTyped,targetTyped,true_and]

end OpenTuring.SetTheory.Supported
