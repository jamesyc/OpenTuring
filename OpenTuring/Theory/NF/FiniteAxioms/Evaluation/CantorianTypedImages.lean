module
public import OpenTuring.SetTheory.Supported.TypedRelationsWitnessOperations
public import OpenTuring.SetTheory.Supported.TypedRelationsSets
import Mathlib.Tactic.FinCases

/-! The three singleton-image clauses at their concrete type assignments.
The image and extraction are the reusable supported-tower operations. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CantorianTypedImages
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Supported
open OpenTuring.SetTheory.Supported.Tower OpenTuring.SetTheory.Supported.Tower.TypedRelations
open OpenTuring.SetTheory.Supported.Tower.TypedOperations

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)

theorem image_extract {levels : Fin 3 → V} (slice : ProperSlice top levels) {object point : V}
    (objectIn : object ∈ value (types ladder top) (levels 1))
    (pointIn : point ∈ value (types ladder top) (levels 1))
    (member : point ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top)
      (singletonImageObject ladder top levels object) (levels 1)) :
    point = singletonObject (levels 0)
      (singletonPreimageObject ladder top ![levels 0,levels 1] point) ∧
    singletonPreimageObject ladder top ![levels 0,levels 1] point ∈
      objectExtension (pool ladder top) (books ladder top) (decoders ladder top) object (levels 0) := by
  obtain ⟨preimage,preimageIn,preimageMember,same⟩ :=
    (singletonImage_spec ladder top slice objectIn pointIn).mp member
  have small : ProperSlice top ![levels 0,levels 1] := {
    bounded := by intro i; fin_cases i <;> exact slice.bounded _
    proper := by intro i; fin_cases i <;> exact slice.proper _
    increases := by intro i; rw [Fin.fin_one_eq_zero i]; exact slice.increases 0 }
  have extracted := singletonPreimage_of_singleton ladder top small preimageIn
  change singletonPreimageObject ladder top ![levels 0,levels 1] (singletonObject (levels 0) preimage) = preimage at extracted
  rw [same,extracted]
  exact ⟨rfl,preimageMember⟩

theorem image_singleton {levels : Fin 3 → V} (slice : ProperSlice top levels) {object point : V}
    (objectIn : object ∈ value (types ladder top) (levels 1))
    (pointIn : point ∈ value (types ladder top) (levels 0))
    (member : point ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top) object (levels 0)) :
    singletonObject (levels 0) point ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top)
      (singletonImageObject ladder top levels object) (levels 1) := by
  exact (singletonImage_spec ladder top slice objectIn
    (singleton_mem ladder top (slice.bounded 1) (slice.proper 0) (slice.increases 0) pointIn)).mpr
      ⟨point,pointIn,member,rfl⟩

end OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CantorianTypedImages
