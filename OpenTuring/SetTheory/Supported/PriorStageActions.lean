module
public import OpenTuring.SetTheory.Supported.StageInvariantDefinability
public import OpenTuring.SetTheory.Supported.SymmetricComprehension

/-! Earlier stage actions supply an actual represented family of lower
maps. Its readback laws discharge the inverse-termination inputs needed
by symmetric comprehension. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def lowerFamiliesHistory (pool books actions height : V) : V :=
  functionGraphOver height (fun beta => lowerFamilies pool books actions beta) (lowerFamilies_at_defined pool books actions)

theorem lowerFamiliesHistory_value {pool books actions height beta : V} (betaIn : beta ∈ height) :
    value (lowerFamiliesHistory pool books actions height) beta = lowerFamilies pool books actions beta :=
  functionGraphOver_value _ _ _ betaIn

theorem ordinary_lower_actions {order : DefinableGlobalWellOrder V}
    {pool types books decoders actions height : V}
    (closed : ClosedPool order pool) (heightIn : height ∈ pool) (ordinal : IsOrdinal height)
    (earlier : ∀ beta ∈ height, beta ≠ 0 → OrdinaryStage pool types books decoders actions beta) :
    LowerActionLaws pool types books height (lowerFamilies pool books actions height) := by
  apply lowerFamilies_laws closed heightIn ordinal
  intro beta betaIn proper
  rw [typeAt_proper proper]
  exact (earlier beta betaIn proper).action

theorem ordinary_alternates {order : DefinableGlobalWellOrder V}
    {pool types books decoders actions height : V}
    (closed : ClosedPool order pool) (heightIn : height ∈ pool) (ordinal : IsOrdinal height)
    (raw : value decoders 0 = rawDecoder pool books)
    (decoding : ∀ beta ∈ height, Decoding pool books beta (typeAt pool types beta) (value decoders beta))
    (earlier : ∀ beta ∈ height, beta ≠ 0 → OrdinaryStage pool types books decoders actions beta) :
    ∀ graph ∈ automorphisms pool books height,
      AlternatesCompatible pool types books decoders height (value (lowerFamilies pool books actions height) graph) := by
  intro graph graphIn
  refine lowerFamilies_alternates closed heightIn ordinal raw decoding ?_ ?_ ?_ graphIn
  · intro beta betaIn proper
    rw [typeAt_proper proper]
    exact (earlier beta betaIn proper).action
  · exact fun beta betaIn proper => (earlier beta betaIn proper).decoder_maps
  · intro beta betaIn proper graph graphIn label labelIn
    exact (earlier beta betaIn proper).action_entries graph graphIn _ ((earlier beta betaIn proper).literals label labelIn)

theorem lowerFamiliesHistory_commutes {pool types books decoders actions height : V}
    (earlier : ∀ beta ∈ height, beta ≠ 0 → OrdinaryStage pool types books decoders actions beta) :
    ∀ beta ∈ height, beta ≠ 0 → ∀ graph ∈ automorphisms pool books beta,
      DecodingCommutes pool books beta (value decoders beta) graph
        (value (value (lowerFamiliesHistory pool books actions height) beta) graph) := by
  intro beta betaIn proper graph graphIn
  rw [lowerFamiliesHistory_value betaIn]
  have decoding : Decoding pool books beta (typeAt pool types beta) (value decoders beta) := by
    rw [typeAt_proper proper]
    exact (earlier beta betaIn proper).decoding
  exact decodingCommutes_of_action_entries ((mem_automorphisms ..).mp graphIn) decoding
    ((earlier beta betaIn proper).decoder_maps graph graphIn)
    (by simpa only [typeAt_proper proper] using (earlier beta betaIn proper).action_entries graph graphIn)

theorem lowerFamiliesHistory_raw {pool books actions height : V} (ordinal : IsOrdinal height) :
    ∀ beta ∈ height, beta ≠ 0 → ∀ graph ∈ automorphisms pool books beta,
      value (value (value (lowerFamiliesHistory pool books actions height) beta) graph) 0 = atomDerivative pool beta graph := by
  intro beta betaIn proper graph graphIn
  have positive : (0 : V) ∈ beta := by
    let _ := ordinal.of_mem betaIn
    rw [zero_def]
    exact IsOrdinal.empty_mem_iff_nonempty.mpr (ne_empty_iff_isNonempty.mp (by simpa only [zero_def] using proper))
  rw [lowerFamiliesHistory_value betaIn, lowerFamilies_lookup graphIn positive, lowerAction_zero]

theorem ordinary_stage_comprehension {order : DefinableGlobalWellOrder V}
    {ladder : V → V} {outer pool types books decoders actions height level X support : V}
    (equations : StageConstruction.StageEquations ladder outer pool height types books decoders actions)
    (closed : ClosedPool order pool) (heightIn : height ∈ pool) (ordinal : IsOrdinal height)
    (outerClosed : ClosedPool order outer) (poolInOuter : pool ∈ outer) (heightInOuter : height ∈ outer)
    (typeBounds : ∀ beta ∈ height, beta ≠ 0 → value types beta ∈ outer)
    (codes : ∀ beta ∈ height, beta ≠ 0 → value books beta ⊆ pool)
    (decoding : ∀ beta ∈ height, Decoding pool books beta (typeAt pool types beta) (value decoders beta))
    (raw : value decoders 0 = rawDecoder pool books)
    (earlier : ∀ beta ∈ height, beta ≠ 0 → OrdinaryStage pool types books decoders actions beta)
    (below : level ∈ height) (typed : X ⊆ typeAt pool types level)
    (finite : InternallyFinite support) (supportType : support ⊆ tokens pool height)
    (stable : ∀ graph ∈ automorphisms pool books height, Fixes graph support →
      image (value (value (lowerFamilies pool books actions height) graph) level) X = X) :
    ∃ object ∈ value types height, objectExtension pool books decoders object level = X ∧
      ObjectSupport pool books height (lowerFamilies pool books actions height) object support := by
  rw [equations.types]
  exact stage_comprehension closed heightIn ordinal outerClosed poolInOuter heightInOuter typeBounds codes decoding
    (lowerFamiliesHistory_commutes earlier) (lowerFamiliesHistory_raw ordinal)
    (ordinary_lower_actions closed heightIn ordinal earlier).permutations
    (ordinary_alternates closed heightIn ordinal raw decoding earlier) below typed finite supportType stable

end OpenTuring.SetTheory.Supported
