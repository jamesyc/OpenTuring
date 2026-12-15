module
public import OpenTuring.SetTheory.Supported.ChosenLabelImages
public import OpenTuring.SetTheory.Supported.PreobjectImages
public import OpenTuring.SetTheory.Graphs.ReplacementImages

/-! Alternate extensions commute with the actual derivative action.
The image set is constructed by Replacement, and both inclusions use
the represented permutation of labels on the two-level path. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

def preobjectImageDef : SetTheorySemisentence 3 :=
  “out maps X. ∀ object, object ∈ out ↔ ∃ previous ∈ X, !movePreobjectDef object maps previous”

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def preobjectImage (maps X : V) : V :=
  repl (movePreobject maps)
    (Language.DefinableFunction₂.comp (F := movePreobject) (hF := movePreobject_defined)
      (Language.DefinableFunction.const maps) (Language.DefinableFunction.projection 0)) X

theorem mem_preobjectImage {maps X object : V} :
    object ∈ preobjectImage maps X ↔ ∃ previous ∈ X, object = movePreobject maps previous := by
  unfold preobjectImage
  exact repl_spec _

theorem preobjectImage_defines : ℒₛₑₜ-function₂[V] (preobjectImage : V → V → V) via preobjectImageDef :=
  .mk fun v => by
    simp [preobjectImageDef, movePreobject_defines.iff,
      mem_ext_iff (y := preobjectImage (v 1) (v 2)), mem_preobjectImage]

theorem alternate_image {order : DefinableGlobalWellOrder V}
    {pool books decoder level graph images maps beta delta carrier X : V}
    (auto : Automorphism pool books level graph) (closed : ClosedPool order pool)
    (index : level ∈ pool) (ordinal : IsOrdinal level) (betaBelow : beta ∈ level)
    (deltaBelow : delta ∈ level) (proper : delta ≠ 0) (different : beta ≠ delta)
    (decoding : Decoding pool books beta carrier decoder) (permutation : Permutation carrier images)
    (commutes : DecodingMaps pool books beta decoder (derivative pool beta level graph) images)
    (typed : X ⊆ carrier)
    (raw : value maps 0 = atomDerivative pool delta (derivative pool delta level graph)) :
    preobjectImage maps (alternate pool books decoder beta delta X) =
      alternate pool books decoder beta delta (image images X) := by
  have deltaIndex := closed.transitive.transitive _ index _ deltaBelow
  have deltaOrdinal : IsOrdinal delta := by let _ := ordinal; exact IsOrdinal.of_mem deltaBelow
  have lowerAuto := auto.derivative closed index ordinal deltaBelow
  have labelPermutation := lowerAuto.labelDerivative closed deltaIndex deltaOrdinal proper
  apply mem_ext_iff.mpr
  intro object
  constructor
  · intro member
    obtain ⟨previous, previousIn, moved⟩ := mem_preobjectImage.mp member
    obtain ⟨label, chosen, previousEq⟩ := mem_alternate.mp previousIn
    obtain ⟨target, _, labelEdge⟩ := exists_of_mem_function labelPermutation.function label chosen.1
    have targetChosen := chosen.transport auto closed index ordinal betaBelow deltaBelow proper different
      decoding permutation commutes typed labelEdge
    have literalMoved := movePreobject_literal closed deltaIndex deltaOrdinal proper lowerAuto raw labelEdge
    exact mem_alternate.mpr ⟨target, targetChosen,
      moved.trans ((congrArg (movePreobject maps) previousEq).trans literalMoved)⟩
  · intro member
    obtain ⟨target, chosen, literalEq⟩ := mem_alternate.mp member
    obtain ⟨label, labelEdge⟩ := mem_range_iff.mp (labelPermutation.onto.symm ▸ chosen.1)
    have sourceChosen := (chosenLabel_transport_iff auto closed index ordinal betaBelow deltaBelow proper different
      decoding permutation commutes typed labelEdge).mpr chosen
    have literalMoved := movePreobject_literal closed deltaIndex deltaOrdinal proper lowerAuto raw labelEdge
    exact mem_preobjectImage.mpr ⟨literal pool label, mem_alternate.mpr ⟨label, sourceChosen, rfl⟩,
      literalEq.trans literalMoved.symm⟩

theorem alternate_relationImage {order : DefinableGlobalWellOrder V}
    {pool books decoder level graph images targetImages maps beta delta carrier X : V}
    (auto : Automorphism pool books level graph) (closed : ClosedPool order pool)
    (index : level ∈ pool) (ordinal : IsOrdinal level) (betaBelow : beta ∈ level)
    (deltaBelow : delta ∈ level) (proper : delta ≠ 0) (different : beta ≠ delta)
    (decoding : Decoding pool books beta carrier decoder) (permutation : Permutation carrier images)
    (commutes : DecodingMaps pool books beta decoder (derivative pool beta level graph) images)
    (typed : X ⊆ carrier)
    (raw : value maps 0 = atomDerivative pool delta (derivative pool delta level graph))
    (function : IsFunction targetImages)
    (literals : ∀ label ∈ Pool.labels pool,
      (⟨literal pool label, movePreobject maps (literal pool label)⟩ₖ : V) ∈ targetImages) :
    image targetImages (alternate pool books decoder beta delta X) =
      alternate pool books decoder beta delta (image images X) := by
  have represented : image targetImages (alternate pool books decoder beta delta X) =
      preobjectImage maps (alternate pool books decoder beta delta X) := by
    apply relationImage_eq_replacement function
    intro object member
    obtain ⟨label, chosen, rfl⟩ := mem_alternate.mp member
    exact literals label chosen.1
  rw [represented]
  exact alternate_image auto closed index ordinal betaBelow deltaBelow proper different
    decoding permutation commutes typed raw

end OpenTuring.SetTheory.Supported
