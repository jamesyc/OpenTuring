module
public import OpenTuring.SetTheory.Supported.StageRecursionPrefixes
public import OpenTuring.SetTheory.Supported.StageDecoderBounds
public import OpenTuring.SetTheory.Supported.StageLiterals
public import OpenTuring.SetTheory.Supported.InducedDecoding

/-! The ordinary invariant of a proper supported stage. Every field is
proved from the computed recursion equations and the preceding stages. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

structure OrdinaryStage (pool types books decoders actions height : V) : Prop where
  decoding : Decoding pool books height (value types height) (value decoders height)
  action : StageActionLaws pool books height (value types height) (value actions height)
  decoder_maps : ∀ graph ∈ automorphisms pool books height,
    DecodingMaps pool books height (value decoders height) graph (value (value actions height) graph)
  action_entries : ∀ graph ∈ automorphisms pool books height, ∀ object ∈ value types height,
    (⟨object, preobjectAct (lowerFamilies pool books actions height) graph object⟩ₖ : V) ∈ value (value actions height) graph
  literals : ∀ label ∈ Pool.labels pool, literal pool label ∈ value types height
  supported : ∀ object ∈ value types height,
    SupportedObject pool types books decoders height (lowerFamilies pool books actions height) object
  decoder_support : ∀ code tuple object, (⟨(⟨code, tuple⟩ₖ : V), object⟩ₖ : V) ∈ value decoders height →
    ObjectSupport pool books height (lowerFamilies pool books actions height) object (range tuple)

namespace StageConstruction

variable {level : V → V} {outer pool types books decoders actions height : V}

theorem StageEquations.codes_subset (equations : StageEquations level outer pool height types books decoders actions) :
    value books height ⊆ level (succ height) := by
  rw [equations.codes]
  exact fun code member => (mem_names.mp member).1

theorem ordinaryStage_of_equations {order : DefinableGlobalWellOrder V}
    (equations : StageEquations level outer pool height types books decoders actions)
    (closed : ClosedPool order pool) (heightIn : height ∈ pool) (ordinal : IsOrdinal height) (proper : height ≠ 0)
    (smallClosed : ClosedPool order (level height)) (smallIndex : height ∈ level height) (included : level height ⊆ pool)
    (nextClosed : ClosedPool order (level (succ height))) (smallInNext : level height ∈ level (succ height))
    (outerClosed : ClosedPool order outer) (poolInOuter : pool ∈ outer) (heightInOuter : height ∈ outer)
    (earlier : ∀ beta ∈ height, beta ≠ 0 → value types beta ∈ outer)
    (codes : LowerCodesIn (level height) books height)
    (decoding : ∀ beta ∈ height, Decoding pool books beta (typeAt pool types beta) (value decoders beta))
    (raw : value decoders 0 = rawDecoder pool books)
    (earlierActions : ∀ beta ∈ height, beta ≠ 0 → StageActionLaws pool books beta (typeAt pool types beta) (value actions beta))
    (earlierDecoders : ∀ beta ∈ height, beta ≠ 0 → ∀ graph ∈ automorphisms pool books beta,
      DecodingMaps pool books beta (value decoders beta) graph (value (value actions beta) graph))
    (earlierLiterals : ∀ beta ∈ height, beta ≠ 0 → ∀ graph ∈ automorphisms pool books beta, ∀ label ∈ Pool.labels pool,
      (⟨literal pool label, preobjectAct (lowerFamilies pool books actions beta) graph (literal pool label)⟩ₖ : V) ∈
        value (value actions beta) graph) :
    OrdinaryStage pool types books decoders actions height := by
  let families := lowerFamilies pool books actions height
  have laws : LowerActionLaws pool types books height families := lowerFamilies_laws closed heightIn ordinal earlierActions
  have commutes : ∀ graph ∈ automorphisms pool books height, ∀ beta ∈ height,
      DecodingMaps pool books beta (value decoders beta) (derivative pool beta height graph)
        (value (value families graph) beta) :=
    fun graph graphIn => lowerFamilies_decoderMaps closed heightIn ordinal raw earlierDecoders graphIn
  have compatible : ∀ graph ∈ automorphisms pool books height,
      AlternatesCompatible pool types books decoders height (value families graph) :=
    fun graph graphIn => lowerFamilies_alternates closed heightIn ordinal raw decoding
      earlierActions earlierDecoders earlierLiterals graphIn
  have action : GroupAction (tokens pool height) (automorphisms pool books height)
      (fun object => object ∈ value types height) (preobjectAct families) := by
    rw [equations.types]
    exact stage_groupAction closed heightIn outerClosed poolInOuter heightInOuter earlier laws compatible
  have complete :
      namedDecoder (level (succ height)) (level height) pool books decoders height families (value types height) ∈
        value types height ^ nameDomain pool height
          (names (level (succ height)) (level height) pool books decoders height families (value types height)) ∧
      range (namedDecoder (level (succ height)) (level height) pool books decoders height families (value types height)) = value types height := by
    rw [equations.types]
    exact stage_namedDecoder closed heightIn ordinal smallClosed smallIndex included nextClosed smallInNext
      outerClosed poolInOuter heightInOuter earlier codes decoding laws commutes compatible
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Decoding, equations.decoder]
    exact (nameDomain_eq_descriptorDomain closed proper equations.codes) ▸ complete
  · rw [equations.actions, equations.types]
    exact stageActions_laws closed heightIn outerClosed poolInOuter heightInOuter earlier laws compatible
  · intro graph graphIn code tuple mapped object target first second maps entry imageEntry
    rw [equations.decoder] at entry ⊢
    rw [equations.actions, stageActions_value graphIn] at imageEntry
    obtain ⟨_, rfl⟩ := stageAction_entry.mp imageEntry
    have signature : SameSignature (kpair.π₁ code) mapped := by
      rcases second.2 with raw | valid
      · exact (proper raw.1).elim
      · exact valid.2.2
    exact namedDecoder_commutes closed heightIn action graphIn second.tuple signature maps entry
  · intro graph graphIn object objectIn
    rw [equations.actions, stageActions_value graphIn]
    exact stageAction_entry.mpr ⟨objectIn, rfl⟩
  · intro label labelIn
    have positive : (0 : V) ∈ height := by
      let _ := ordinal
      rw [zero_def]
      exact IsOrdinal.empty_mem_iff_nonempty.mpr (ne_empty_iff_isNonempty.mp (by simpa only [zero_def] using proper))
    rw [equations.types]
    exact (SupportedObject.literal closed heightIn ordinal positive (fun graph graphIn => by
      rw [lowerFamilies_lookup graphIn positive, lowerAction_zero]) labelIn).in_stage
        outerClosed poolInOuter heightInOuter earlier
  · intro object objectIn
    rw [equations.types] at objectIn
    exact (mem_stageObjects.mp objectIn).2
  · intro code tuple object entry
    rw [equations.decoder] at entry
    exact namedDecoder_support closed heightIn included action entry

theorem type_bound_of_equations {order : DefinableGlobalWellOrder V}
    (equations : StageEquations level outer pool height types books decoders actions)
    (ordinary : OrdinaryStage pool types books decoders actions height)
    (closed : ClosedPool order pool) (proper : height ≠ 0)
    (outerClosed : ClosedPool order outer) (nextInOuter : level (succ height) ∈ outer) (poolInOuter : pool ∈ outer) :
    value types height ∈ outer := by
  have bounded : value types height ⊆ outer := by
    rw [equations.types]
    exact fun _ member => (mem_stageObjects.mp member).1
  have function := ordinary.decoding.function
  have onto := ordinary.decoding.onto
  rw [equations.decoder] at function onto
  rw [← nameDomain_eq_descriptorDomain closed proper equations.codes] at function
  exact namedDecoder_carrier_bound outerClosed nextInOuter poolInOuter bounded function onto

end StageConstruction
end OpenTuring.SetTheory.Supported
