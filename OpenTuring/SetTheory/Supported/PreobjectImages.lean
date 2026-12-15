module
public import OpenTuring.SetTheory.Supported.Preobjects
public import OpenTuring.SetTheory.Supported.RawDerivatives

/-! The actual image of a canonical preobject under a represented family
of lower maps. Group laws follow from composition of those lower graphs. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

def movePreobjectDef : SetTheorySemisentence 3 :=
  f“out maps object. !preobjectCodeDef out (!kpair.π₁.dfn object)
    (!image.dfn (!value.dfn maps (!kpair.π₁.dfn object)) (!kpair.π₂.dfn object))”

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def movePreobject (maps object : V) : V :=
  preobjectCode (kpair.π₁ object) (image (value maps (kpair.π₁ object)) (kpair.π₂ object))

theorem movePreobject_defines : ℒₛₑₜ-function₂[V] (movePreobject : V → V → V) via movePreobjectDef :=
  .mk fun v => by
    simp [movePreobjectDef, preobjectCode_defines.iff, kpair.π₁.defined.iff,
      kpair.π₂.defined.iff, image.defined.iff, value.defined.iff, movePreobject]

theorem movePreobject_defined : ℒₛₑₜ-function₂[V] (movePreobject : V → V → V) :=
  movePreobject_defines.to_definable

@[simp] theorem movePreobject_empty (maps : V) : movePreobject maps (emptyPreobject : V) = emptyPreobject := by
  simp [movePreobject, emptyPreobject]

@[simp] theorem movePreobject_contents (maps object : V) :
    kpair.π₂ (movePreobject maps object) = image (value maps (kpair.π₁ object)) (kpair.π₂ object) :=
  preobjectCode_contents ..

theorem movePreobject_level {pool types height maps object : V}
    (permutations : ∀ level ∈ height, Permutation (typeAt pool types level) (value maps level))
    (formed : Preobject pool types height object) (populated : kpair.π₂ object ≠ ∅) :
    kpair.π₁ (movePreobject maps object) = kpair.π₁ object := by
  have typed := formed.2.2 populated
  have imagePopulated := relationImage_nonempty (permutations _ typed.1).function typed.2
    (ne_empty_iff_isNonempty.mp populated)
  rw [movePreobject, preobjectCode_nonempty (ne_empty_iff_isNonempty.mpr imagePopulated), kpair.π₁_kpair]

theorem Preobject.move {pool types height maps object : V}
    (permutations : ∀ level ∈ height, Permutation (typeAt pool types level) (value maps level))
    (formed : Preobject pool types height object) : Preobject pool types height (movePreobject maps object) := by
  by_cases empty : kpair.π₂ object = ∅
  · rw [formed.contents_empty_iff.mp empty, movePreobject_empty]
    exact Preobject.empty ..
  · have typed := formed.2.2 empty
    exact Preobject.code typed.1 (permutations _ typed.1).image_subset

theorem movePreobject_identity {pool types height maps object : V}
    (identities : ∀ level ∈ height, value maps level = SetTheory.identity (typeAt pool types level))
    (formed : Preobject pool types height object) : movePreobject maps object = object := by
  by_cases empty : kpair.π₂ object = ∅
  · rw [formed.contents_empty_iff.mp empty, movePreobject_empty]
  · have typed := formed.2.2 empty
    rw [movePreobject, identities _ typed.1, relationImage_identity typed.2]
    exact formed.eq_code

theorem movePreobject_compose {pool types height first second composite object : V}
    (firstPermutations : ∀ level ∈ height, Permutation (typeAt pool types level) (value first level))
    (compositions : ∀ level ∈ height,
      value composite level = SetTheory.compose (value first level) (value second level))
    (formed : Preobject pool types height object) :
    movePreobject second (movePreobject first object) = movePreobject composite object := by
  by_cases empty : kpair.π₂ object = ∅
  · rw [formed.contents_empty_iff.mp empty]
    simp only [movePreobject_empty]
  · have typed := formed.2.2 empty
    unfold movePreobject at *
    have level := movePreobject_level firstPermutations formed empty
    change kpair.π₁ (preobjectCode _ _) = _ at level
    rw [level, preobjectCode_contents, compositions _ typed.1, relationImage_compose]

theorem movePreobject_literal {order : DefinableGlobalWellOrder V}
    {pool books level graph maps label target : V} (closed : ClosedPool order pool)
    (index : level ∈ pool) (ordinal : IsOrdinal level) (proper : level ≠ 0)
    (auto : Automorphism pool books level graph)
    (raw : value maps 0 = atomDerivative pool level graph)
    (labelEdge : (⟨label, target⟩ₖ : V) ∈ labelDerivative pool level graph) :
    movePreobject maps (literal pool label) = literal pool target := by
  have targetLabel := ((labelDerivative_entry ..).mp labelEdge).2.1
  have populated := ne_empty_iff_isNonempty.mpr (neighbourhood_nonempty closed targetLabel)
  rw [movePreobject, literal_level, literal_contents, raw,
    auto.neighbourhood_image closed index ordinal proper labelEdge, preobjectCode_nonempty populated]
  rfl

end OpenTuring.SetTheory.Supported
