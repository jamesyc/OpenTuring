module
public import OpenTuring.SetTheory.Omega.ModelStructure
public import OpenTuring.FirstOrder.DirectTranslation.Composition

/-! The canonical omega interpretation with its standard arithmetic
structure, retaining the literal underlying-set embedding. -/
@[expose] public section
namespace OpenTuring.OmegaInterpretation
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def arithmeticReading : arithmeticTranslation.toTemplates.ModelReading V
    (arithmeticTranslation.Model V) where
  embed := ⟨DirectTranslation.Model.val,
    fun _ _ same => DirectTranslation.Model.val_inj_iff.mp same⟩
  domain x := ⟨fun inside => ⟨⟨x,inside⟩,rfl⟩,
    fun ⟨point,same⟩ => same ▸ point.dom⟩
  relation symbol arguments := by
    rw [← interpreted_structure_eq_standard]
    exact Iff.rfl
  function symbol arguments output := by
    rw [← interpreted_structure_eq_standard]
    exact DirectTranslation.Model.func_iff.symm

@[simp] theorem arithmeticReading_embed (n : arithmeticTranslation.Model V) :
    arithmeticReading.embed n = n.val := rfl

end OpenTuring.OmegaInterpretation
