module
public import OpenTuring.SetTheory.Supported.Decoding
public import OpenTuring.SetTheory.Supported.PreobjectImages

/-! Equivariance is an invariant of a decoder and an actual represented
lower action family. In particular its descriptor tuple supports its value. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

def decodingCommutesDef : SetTheorySemisentence 6 :=
  f“pool books level decoder graph maps. ∀ code, ∀ tuple, ∀ mapped, ∀ object,
    !descriptorDef pool books level code tuple → !mapsTupleDef graph tuple mapped →
    !kpair.dfn (!kpair.dfn code tuple) object ∈ decoder →
    !kpair.dfn (!kpair.dfn code mapped) (!movePreobjectDef maps object) ∈ decoder”

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def DecodingCommutes (pool books level decoder graph maps : V) : Prop :=
  ∀ code tuple mapped object, Descriptor pool books level code tuple → MapsTuple graph tuple mapped →
    (⟨(⟨code, tuple⟩ₖ : V), object⟩ₖ : V) ∈ decoder →
    (⟨(⟨code, mapped⟩ₖ : V), movePreobject maps object⟩ₖ : V) ∈ decoder

theorem decodingCommutes_defines : Defined
    (fun v : Fin 6 → V => DecodingCommutes (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) decodingCommutesDef :=
  .mk fun v => by
    simp [decodingCommutesDef, descriptor_defines.iff, mapsTuple_defines.iff,
      movePreobject_defines.iff, kpair.defined.iff, DecodingCommutes,
      Semiformula.eval_nestFormulae, Matrix.vecForall_iff, Matrix.empty_eq, Fin.forall_fin_succ]
    constructor
    · intro h code tuple mapped object descriptor maps entry
      apply h code tuple mapped object ?_ ?_ entry
      · rintro _ _ _ _ _ rfl rfl rfl rfl rfl
        exact descriptor
      · rintro _ _ _ rfl rfl rfl
        exact maps
    · intro h code tuple mapped object descriptor maps entry
      exact h code tuple mapped object (descriptor _ _ _ _ _ rfl rfl rfl rfl rfl)
        (maps _ _ _ rfl rfl rfl) entry

theorem DecodingCommutes.fixed {pool books level decoder graph maps carrier code tuple object : V}
    (commutes : DecodingCommutes pool books level decoder graph maps)
    (decoding : Decoding pool books level carrier decoder)
    (descriptor : Descriptor pool books level code tuple)
    (entry : (⟨(⟨code, tuple⟩ₖ : V), object⟩ₖ : V) ∈ decoder)
    (fixed : Fixes graph (range tuple)) : movePreobject maps object = object := by
  have mapsTuple : MapsTuple graph tuple tuple :=
    ⟨descriptor.tuple.sequence, descriptor.tuple.sequence, rfl,
      fun i member => fixed _ (mem_range_of_kpair_mem (descriptor.tuple.sequence.znth member))⟩
  exact decoding.unique (commutes code tuple tuple object descriptor mapsTuple entry) entry

end OpenTuring.SetTheory.Supported
