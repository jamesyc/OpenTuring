module
public import OpenTuring.SetTheory.Supported.InducedActions
public import OpenTuring.SetTheory.Supported.RawDecodingEquivariance
public import OpenTuring.SetTheory.Supported.DescriptorActions

/-! Earlier decoder equivariance induces the precise derivative law at
the next stage. Literal action entries then give alternate-extension
compatibility, using the actual represented lower families. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem lowerFamilies_decoderMaps {order : DefinableGlobalWellOrder V}
    {pool books decoders actions height graph : V}
    (closed : ClosedPool order pool) (heightIn : height ∈ pool) (ordinal : IsOrdinal height)
    (raw : value decoders 0 = rawDecoder pool books)
    (earlier : ∀ beta ∈ height, beta ≠ 0 → ∀ moving ∈ automorphisms pool books beta,
      DecodingMaps pool books beta (value decoders beta) moving (value (value actions beta) moving))
    (graphIn : graph ∈ automorphisms pool books height) : ∀ beta ∈ height,
    DecodingMaps pool books beta (value decoders beta) (derivative pool beta height graph)
      (value (value (lowerFamilies pool books actions height) graph) beta) := by
  have auto := (mem_automorphisms ..).mp graphIn
  intro beta betaIn
  rw [lowerFamilies_lookup graphIn betaIn]
  by_cases proper : beta = 0
  · rw [proper, raw, lowerAction_zero]
    exact raw_decoding_maps closed auto.function
  · rw [lowerAction_proper proper]
    exact earlier beta betaIn proper _ ((mem_automorphisms ..).mpr (auto.derivative closed heightIn ordinal betaIn))

theorem lowerFamilies_alternates {order : DefinableGlobalWellOrder V}
    {pool types books decoders actions height graph : V}
    (closed : ClosedPool order pool) (heightIn : height ∈ pool) (ordinal : IsOrdinal height)
    (raw : value decoders 0 = rawDecoder pool books)
    (decoding : ∀ beta ∈ height, Decoding pool books beta (typeAt pool types beta) (value decoders beta))
    (earlierActions : ∀ beta ∈ height, beta ≠ 0 →
      StageActionLaws pool books beta (typeAt pool types beta) (value actions beta))
    (earlierDecoders : ∀ beta ∈ height, beta ≠ 0 → ∀ moving ∈ automorphisms pool books beta,
      DecodingMaps pool books beta (value decoders beta) moving (value (value actions beta) moving))
    (earlierLiterals : ∀ beta ∈ height, beta ≠ 0 → ∀ moving ∈ automorphisms pool books beta,
      ∀ label ∈ Pool.labels pool,
      (⟨literal pool label, preobjectAct (lowerFamilies pool books actions beta) moving (literal pool label)⟩ₖ : V) ∈
        value (value actions beta) moving)
    (graphIn : graph ∈ automorphisms pool books height) :
    AlternatesCompatible pool types books decoders height (value (lowerFamilies pool books actions height) graph) := by
  have auto := (mem_automorphisms ..).mp graphIn
  have laws := lowerFamilies_laws closed heightIn ordinal earlierActions
  let maps (beta : V) := value (lowerFamilies pool books actions beta) (derivative pool beta height graph)
  have mapsDefined : ℒₛₑₜ-function₁[V] maps := by
    have familyDefined : ℒₛₑₜ-function₁[V] (fun beta => lowerFamilies pool books actions beta) :=
      Language.DefinableFunction₄.comp (F := lowerFamilies) (hF := lowerFamilies_defines.to_definable)
        (Language.DefinableFunction.const pool) (Language.DefinableFunction.const books)
        (Language.DefinableFunction.const actions) (Language.DefinableFunction.projection 0)
    have derivativeDefined : ℒₛₑₜ-function₁[V] (fun beta => derivative pool beta height graph) :=
      Language.DefinableFunction₄.comp (F := derivative) (hF := derivative_defined)
        (Language.DefinableFunction.const pool) (Language.DefinableFunction.projection 0)
        (Language.DefinableFunction.const height) (Language.DefinableFunction.const graph)
    exact Language.DefinableFunction₂.comp (F := value) familyDefined derivativeDefined
  let lower := functionGraphOver height maps mapsDefined
  have lookup {beta : V} (betaIn : beta ∈ height) : value lower beta = maps beta :=
    functionGraphOver_value _ _ _ betaIn
  apply alternatesCompatible_of_actions (lower := lower) auto closed heightIn ordinal decoding
    (laws.permutations graph graphIn) (lowerFamilies_decoderMaps closed heightIn ordinal raw earlierDecoders graphIn)
  · intro beta betaIn proper
    have lowerIn := (mem_automorphisms ..).mpr (auto.derivative closed heightIn ordinal betaIn)
    have betaOrdinal := ordinal.of_mem betaIn
    have positive : (0 : V) ∈ beta := by
      let _ := betaOrdinal
      rw [zero_def]
      exact IsOrdinal.empty_mem_iff_nonempty.mpr (ne_empty_iff_isNonempty.mp (by simpa only [zero_def] using proper))
    rw [lookup betaIn]
    change value (value (lowerFamilies pool books actions beta) (derivative pool beta height graph)) 0 = _
    rw [lowerFamilies_lookup lowerIn positive, lowerAction_zero]
  · intro beta betaIn proper label labelIn
    rw [lookup betaIn, lowerFamilies_lookup graphIn betaIn, lowerAction_proper proper]
    exact earlierLiterals beta betaIn proper _
      ((mem_automorphisms ..).mpr (auto.derivative closed heightIn ordinal betaIn)) label labelIn

theorem decodingCommutes_of_action_entries {pool types books decoders actions families beta graph : V}
    (auto : Automorphism pool books beta graph)
    (decoding : Decoding pool books beta (typeAt pool types beta) (value decoders beta))
    (maps : DecodingMaps pool books beta (value decoders beta) graph (value (value actions beta) graph))
    (entries : ∀ object ∈ typeAt pool types beta,
      (⟨object, preobjectAct families graph object⟩ₖ : V) ∈ value (value actions beta) graph) :
    DecodingCommutes pool books beta (value decoders beta) graph (value families graph) := by
  intro code tuple mapped object descriptor tupleMap entry
  exact maps code tuple mapped object _ descriptor (descriptor.map auto tupleMap) tupleMap entry
    (entries object (mem_of_mem_functions decoding.function entry).2)

end OpenTuring.SetTheory.Supported
