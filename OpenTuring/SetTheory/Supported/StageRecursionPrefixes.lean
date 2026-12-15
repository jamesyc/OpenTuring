module
public import OpenTuring.SetTheory.Supported.StageRecursion
public import OpenTuring.SetTheory.Supported.NamePrefixes

/-! The recursion equations remain valid when an initial history is
viewed inside a longer represented history. No equality of towers built
over different outer pools is asserted. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported.StageConstruction
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable (level : V → V) [ℒₛₑₜ-function₁[V] level] (outer pool : V)

theorem properRecord_prefix_congr {height t1 t2 b1 b2 d1 d2 a1 a2 : V}
    (typed : ∀ beta ∈ height, beta ≠ 0 → value t1 beta = value t2 beta)
    (coded : ∀ beta ∈ height, beta ≠ 0 → value b1 beta = value b2 beta)
    (decoded : ∀ beta ∈ height, value d1 beta = value d2 beta)
    (acted : ∀ beta ∈ height, beta ≠ 0 → value a1 beta = value a2 beta) :
    properRecord level outer pool height t1 b1 d1 a1 = properRecord level outer pool height t2 b2 d2 a2 := by
  dsimp only [properRecord]
  rw [lowerFamilies_prefix_congr coded acted]
  rw [stageObjects_prefix_congr typed coded decoded]
  have formed : ∀ object ∈ stageObjects outer pool t2 b2 d2 height (lowerFamilies pool b2 a2 height),
      Preobject pool t2 height object := fun object member => (mem_stageObjects.mp member).2.1.1
  rw [names_prefix_congr coded decoded formed, namedDecoder_prefix_congr coded decoded formed,
    stageActions_books_congr coded]

theorem data_in_later_history (height : Ordinal V) {bound : V}
    (included : (height : V) ⊆ bound) (proper : (height : V) ≠ 0) :
    data level outer pool height = properRecord level outer pool height
      (types level outer pool bound) (books level outer pool bound)
      (decoders level outer pool bound) (actions level outer pool bound) := by
  rw [data_proper level outer pool height proper]
  apply properRecord_prefix_congr
  · intro beta betaIn _
    rw [types_value level outer pool betaIn, types_value level outer pool (included beta betaIn)]
  · intro beta betaIn _
    rw [books_value level outer pool betaIn, books_value level outer pool (included beta betaIn)]
  · intro beta betaIn
    rw [decoders_value level outer pool betaIn, decoders_value level outer pool (included beta betaIn)]
  · intro beta betaIn _
    rw [actions_value level outer pool betaIn, actions_value level outer pool (included beta betaIn)]

/-- These equations expose only the actual stored sets and graphs. -/
structure StageEquations (height typeGraph bookGraph decoderGraph actionGraph : V) : Prop where
  types : value typeGraph height = stageObjects outer pool typeGraph bookGraph decoderGraph height
    (lowerFamilies pool bookGraph actionGraph height)
  codes : value bookGraph height = names (level (succ height)) (level height) pool bookGraph decoderGraph height
    (lowerFamilies pool bookGraph actionGraph height) (value typeGraph height)
  decoder : value decoderGraph height = namedDecoder (level (succ height)) (level height) pool bookGraph decoderGraph height
    (lowerFamilies pool bookGraph actionGraph height) (value typeGraph height)
  actions : value actionGraph height = stageActions pool bookGraph height (value typeGraph height)
    (lowerFamilies pool bookGraph actionGraph height)

theorem equations (height : Ordinal V) {bound : V}
    (included : (height : V) ⊆ bound) (heightIn : (height : V) ∈ bound) (proper : (height : V) ≠ 0) :
    StageEquations level outer pool height (types level outer pool bound) (books level outer pool bound)
      (decoders level outer pool bound) (actions level outer pool bound) := by
  have computed := data_in_later_history level outer pool height included proper
  have typed := congrArg StageRecord.types computed
  have coded := congrArg StageRecord.codes computed
  have decoded := congrArg StageRecord.decoder computed
  have acted := congrArg StageRecord.actions computed
  simp only [properRecord, StageRecord.types_make, StageRecord.codes_make,
    StageRecord.decoder_make, StageRecord.actions_make] at typed coded decoded acted
  have storedTypes : value (types level outer pool bound) height =
      stageObjects outer pool (types level outer pool bound) (books level outer pool bound)
        (decoders level outer pool bound) height (lowerFamilies pool (books level outer pool bound) (actions level outer pool bound) height) :=
    (types_value level outer pool heightIn).trans typed
  refine ⟨storedTypes, ?_, ?_, ?_⟩
  · rw [storedTypes, books_value level outer pool heightIn]
    exact coded
  · rw [storedTypes, decoders_value level outer pool heightIn]
    exact decoded
  · rw [storedTypes, actions_value level outer pool heightIn]
    exact acted

end OpenTuring.SetTheory.Supported.StageConstruction
