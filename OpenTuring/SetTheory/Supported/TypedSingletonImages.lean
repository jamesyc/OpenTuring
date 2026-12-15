module
public import OpenTuring.SetTheory.Supported.CanonicalMixedGraphDefinitions
public import OpenTuring.SetTheory.Supported.TypedRelationsLaws

/-! Recovering the complete member set from a represented singleton image.
The statement concerns every member, independently of any naming language. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported.Tower.TypedRelations
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)

theorem singletonImage_extension_iff {levels : Fin 3 → V} (slice : ProperSlice top levels)
    {object : V} (typed : object ∈ value (types ladder top) (levels 1)) (point : V) :
    point ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top)
      (singletonImageObject ladder top levels object) (levels 1) ↔
    ∃ preimage ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top) object (levels 0),
      point = singletonObject (levels 0) preimage := by
  constructor
  · intro member
    have pointIn := extension_typed ladder top (slice.bounded 2) (slice.proper 2) (slice.proper 1)
      (slice.below (show NextSort (1 : Fin 3) 2 from rfl)) (singletonImage_mem ladder top slice object) point member
    obtain ⟨preimage,_,inside,same⟩ := (singletonImage_spec ladder top slice typed pointIn).mp member
    exact ⟨preimage,inside,same⟩
  · rintro ⟨preimage,inside,rfl⟩
    have preimageIn := extension_typed ladder top (slice.bounded 1) (slice.proper 1) (slice.proper 0)
      (slice.increases 0) typed preimage inside
    exact (singletonImage_singleton ladder top slice typed preimageIn).mpr inside

theorem singletonPreimage_image {levels : Fin 3 → V} (slice : ProperSlice top levels)
    {object : V} (typed : object ∈ value (types ladder top) (levels 1)) :
    singletonPreimage ladder top (levels 0) (levels 1) (singletonImageObject ladder top levels object) =
      objectExtension (pool ladder top) (books ladder top) (decoders ladder top) object (levels 0) := by
  apply mem_ext_iff.mpr
  intro point
  rw [mem_singletonPreimage]
  constructor
  · rintro ⟨pointIn,member⟩
    exact (singletonImage_singleton ladder top slice typed pointIn).mp member
  · intro member
    have pointIn := extension_typed ladder top (slice.bounded 1) (slice.proper 1) (slice.proper 0)
      (slice.increases 0) typed point member
    exact ⟨pointIn,(singletonImage_singleton ladder top slice typed pointIn).mpr member⟩

end OpenTuring.SetTheory.Supported.Tower.TypedRelations
