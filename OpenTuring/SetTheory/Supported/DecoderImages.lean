module
public import OpenTuring.SetTheory.Supported.Decoding
public import OpenTuring.SetTheory.Actions.Permutations
public import OpenTuring.SetTheory.Graphs.TupleMapping

/-! Equivariance of represented decoders with respect to tuple graphs and
object graphs. Inverse equivariance follows from actual bijectivity. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

def decodingMapsDef : SetTheorySemisentence 6 :=
  f“pool books level decoder graph images. ∀ code, ∀ tuple, ∀ mapped, ∀ object, ∀ target,
    !descriptorDef pool books level code tuple → !descriptorDef pool books level code mapped →
    !mapsTupleDef graph tuple mapped → !kpair.dfn (!kpair.dfn code tuple) object ∈ decoder →
    !kpair.dfn object target ∈ images → !kpair.dfn (!kpair.dfn code mapped) target ∈ decoder”

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def DecodingMaps (pool books level decoder graph images : V) : Prop :=
  ∀ code tuple mapped object target, Descriptor pool books level code tuple →
    Descriptor pool books level code mapped → MapsTuple graph tuple mapped →
    (⟨(⟨code, tuple⟩ₖ : V), object⟩ₖ : V) ∈ decoder → (⟨object, target⟩ₖ : V) ∈ images →
    (⟨(⟨code, mapped⟩ₖ : V), target⟩ₖ : V) ∈ decoder

theorem decodingMaps_defines : Defined
    (fun v : Fin 6 → V => DecodingMaps (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) decodingMapsDef :=
  .mk fun v => by
    simp [decodingMapsDef, descriptor_defines.iff, mapsTuple_defines.iff, kpair.defined.iff,
      DecodingMaps, Semiformula.eval_nestFormulae, Matrix.vecForall_iff, Matrix.empty_eq, Fin.forall_fin_succ]
    constructor
    · intro h code tuple mapped object target first second maps entry imageEntry
      apply h code tuple mapped object target ?_ ?_ ?_ entry imageEntry
      · rintro _ _ _ _ _ rfl rfl rfl rfl rfl
        exact first
      · rintro _ _ _ _ _ rfl rfl rfl rfl rfl
        exact second
      · rintro _ _ _ rfl rfl rfl
        exact maps
    · intro h code tuple mapped object target first second maps entry imageEntry
      exact h code tuple mapped object target (first _ _ _ _ _ rfl rfl rfl rfl rfl)
        (second _ _ _ _ _ rfl rfl rfl rfl rfl) (maps _ _ _ rfl rfl rfl) entry imageEntry

theorem DecodingMaps.membership_iff {order : DefinableGlobalWellOrder V}
    {pool books level decoder graph images carrier code tuple mapped X : V}
    (closed : ClosedPool order pool) (decoding : Decoding pool books level carrier decoder)
    (permutation : Permutation carrier images) (commutes : DecodingMaps pool books level decoder graph images)
    (first : Descriptor pool books level code tuple) (second : Descriptor pool books level code mapped)
    (maps : MapsTuple graph tuple mapped) (typed : X ⊆ carrier) :
    (∃ object ∈ X, (⟨(⟨code, tuple⟩ₖ : V), object⟩ₖ : V) ∈ decoder) ↔
      ∃ target ∈ image images X, (⟨(⟨code, mapped⟩ₖ : V), target⟩ₖ : V) ∈ decoder := by
  constructor
  · rintro ⟨object, objectIn, entry⟩
    obtain ⟨target, _, imageEntry⟩ := exists_of_mem_function permutation.function object (typed object objectIn)
    exact ⟨target, mem_relationImage.mpr ⟨object, objectIn, imageEntry⟩,
      commutes code tuple mapped object target first second maps entry imageEntry⟩
  · rintro ⟨target, targetIn, targetEntry⟩
    obtain ⟨original, originalIn, imageEntry⟩ := mem_relationImage.mp targetIn
    obtain ⟨valueIn, valueEntry⟩ := Decoding.descriptor_value closed decoding first
    obtain ⟨moved, _, movedEntry⟩ := exists_of_mem_function permutation.function _ valueIn
    have actual := commutes code tuple mapped _ moved first second maps valueEntry movedEntry
    have targetEq := decoding.unique actual targetEntry
    have sourceEq := permutation.injective _ original target (targetEq ▸ movedEntry) imageEntry
    exact ⟨original, originalIn, sourceEq ▸ valueEntry⟩

theorem DecodingMaps.reverse {order : DefinableGlobalWellOrder V}
    {pool books level decoder graph images carrier : V} (closed : ClosedPool order pool)
    (decoding : Decoding pool books level carrier decoder) (permutation : Permutation carrier images)
    (function : IsFunction graph) (commutes : DecodingMaps pool books level decoder graph images) :
    DecodingMaps pool books level decoder (reverseGraph graph) (reverseGraph images) := by
  intro code tuple mapped object target first second maps entry imageEntry
  have forwardMaps : MapsTuple graph mapped tuple := by
    simpa only [reverseGraph_involution function] using maps.reverse
  obtain ⟨valueIn, valueEntry⟩ := Decoding.descriptor_value closed decoding second
  obtain ⟨moved, _, movedEntry⟩ := exists_of_mem_function permutation.function _ valueIn
  have actual := commutes code mapped tuple _ moved second first forwardMaps valueEntry movedEntry
  have same := decoding.unique actual entry
  have originalEq := permutation.injective _ target object (same ▸ movedEntry) (reverseGraph_entry.mp imageEntry)
  exact originalEq ▸ valueEntry

end OpenTuring.SetTheory.Supported
