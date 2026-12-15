module
public import OpenTuring.SetTheory.Supported.Literals
public import OpenTuring.SetTheory.Graphs.FunctionFamilies

/-! Canonical preobject codes and their represented lower type family.
All empty preobjects have one code.  Bounding a preobject in the outer
closed pool follows from the actual earlier type-set bounds. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order

def rawTypeDef : SetTheorySemisentence 2 :=
  “out pool. ∀ x, x ∈ out ↔ x ∈ pool ∧ !Pool.isAtomDef x”

def typeAtDef : SetTheorySemisentence 4 :=
  f“out pool types level. (!Pool.zeroDef level ∧ !rawTypeDef out pool) ∨
    (¬!Pool.zeroDef level ∧ out = !value.dfn types level)”

def preobjectCodeDef : SetTheorySemisentence 3 :=
  f“out level contents. (!Pool.zeroDef contents ∧ out = !kpair.dfn (!Pool.zeroDef) contents) ∨
    (¬!Pool.zeroDef contents ∧ out = !kpair.dfn level contents)”

def preobjectDef : SetTheorySemisentence 4 :=
  f“pool types height object. object = !kpair.dfn (!kpair.π₁.dfn object) (!kpair.π₂.dfn object) ∧
    (!Pool.zeroDef (!kpair.π₂.dfn object) → !Pool.zeroDef (!kpair.π₁.dfn object)) ∧
    (¬!Pool.zeroDef (!kpair.π₂.dfn object) →
      !kpair.π₁.dfn object ∈ height ∧
      ∀ x ∈ !kpair.π₂.dfn object, x ∈ !typeAtDef pool types (!kpair.π₁.dfn object))”

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def typeAt (pool types level : V) : V := by
  classical
  exact if level = 0 then Pool.atoms pool else value types level

noncomputable def emptyPreobject : V := ⟨(0 : V), (∅ : V)⟩ₖ

noncomputable def preobjectCode (level contents : V) : V := by
  classical
  exact if contents = ∅ then emptyPreobject else ⟨level, contents⟩ₖ

def Preobject (pool types height object : V) : Prop :=
  object = (⟨kpair.π₁ object, kpair.π₂ object⟩ₖ : V) ∧
  (kpair.π₂ object = ∅ → kpair.π₁ object = 0) ∧
  (kpair.π₂ object ≠ ∅ → kpair.π₁ object ∈ height ∧ kpair.π₂ object ⊆ typeAt pool types (kpair.π₁ object))

theorem rawType_defines : ℒₛₑₜ-function₁[V] (Pool.atoms : V → V) via rawTypeDef :=
  .mk fun v => by simp [rawTypeDef, Pool.isAtom_defines.iff, mem_ext_iff (y := Pool.atoms (v 1)), Pool.mem_atoms]

theorem typeAt_defines : ℒₛₑₜ-function₃[V] (typeAt : V → V → V → V) via typeAtDef :=
  .mk fun v => by
    classical
    by_cases raw : v 3 = 0 <;>
      simp [typeAtDef, Pool.zeroDef_defines.iff, rawType_defines.iff, value.defined.iff, typeAt, raw]

theorem typeAt_defined : ℒₛₑₜ-function₃[V] (typeAt : V → V → V → V) := typeAt_defines.to_definable

theorem preobjectCode_defines : ℒₛₑₜ-function₂[V] (preobjectCode : V → V → V) via preobjectCodeDef :=
  .mk fun v => by
    classical
    by_cases empty : v 2 = ∅ <;>
      simp [preobjectCodeDef, Pool.zeroDef_defines.iff, kpair.defined.iff,
        preobjectCode, emptyPreobject, zero_def, empty]

theorem preobject_defines : Defined
    (fun v : Fin 4 → V => Preobject (v 0) (v 1) (v 2) (v 3)) preobjectDef :=
  .mk fun v => by
    simp [preobjectDef, kpair.defined.iff, kpair.π₁.defined.iff, kpair.π₂.defined.iff,
      Pool.zeroDef_defines.iff, typeAt_defines.iff, Preobject, zero_def, subset_def]

theorem preobject_defined : ℒₛₑₜ-relation₄[V] (Preobject : V → V → V → V → Prop) :=
  preobject_defines.to_definable

@[simp] theorem typeAt_zero (pool types : V) : typeAt pool types 0 = Pool.atoms pool := by simp [typeAt]

theorem typeAt_proper {pool types level : V} (proper : level ≠ 0) : typeAt pool types level = value types level := by
  simp [typeAt, proper]

@[simp] theorem preobjectCode_empty (level : V) : preobjectCode level (∅ : V) = emptyPreobject := by
  simp [preobjectCode]

theorem preobjectCode_nonempty {level contents : V} (populated : contents ≠ ∅) :
    preobjectCode level contents = (⟨level, contents⟩ₖ : V) := by simp [preobjectCode, populated]

@[simp] theorem preobjectCode_contents (level contents : V) : kpair.π₂ (preobjectCode level contents) = contents := by
  classical
  by_cases empty : contents = ∅ <;> simp [preobjectCode, emptyPreobject, empty]

theorem Preobject.empty (pool types height : V) : Preobject pool types height (emptyPreobject : V) := by
  simp [Preobject, emptyPreobject]

theorem Preobject.code {pool types height level contents : V} (below : level ∈ height)
    (typed : contents ⊆ typeAt pool types level) : Preobject pool types height (preobjectCode level contents) := by
  classical
  by_cases empty : contents = ∅
  · simpa only [empty, preobjectCode_empty] using Preobject.empty pool types height
  · rw [preobjectCode_nonempty empty]
    simp only [Preobject, kpair.π₁_kpair, kpair.π₂_kpair]
    exact ⟨True.intro, fun absurd => (empty absurd).elim, fun _ => ⟨below, typed⟩⟩

theorem Preobject.eq_code {pool types height object : V} (formed : Preobject pool types height object) :
    preobjectCode (kpair.π₁ object) (kpair.π₂ object) = object := by
  classical
  by_cases empty : kpair.π₂ object = ∅
  · rw [empty, preobjectCode_empty, formed.1, empty, formed.2.1 empty]
    rfl
  · rw [preobjectCode_nonempty empty]
    exact formed.1.symm

theorem Preobject.contents_empty_iff {pool types height object : V} (formed : Preobject pool types height object) :
    kpair.π₂ object = ∅ ↔ object = emptyPreobject := by
  constructor
  · intro empty
    rw [formed.1, empty, formed.2.1 empty]
    rfl
  · intro same
    simp [same, emptyPreobject]

theorem Preobject.in_outer {order : DefinableGlobalWellOrder V} {outer pool types height object : V}
    (closed : ClosedPool order outer) (poolIn : pool ∈ outer) (heightIn : height ∈ outer)
    (earlier : ∀ level ∈ height, level ≠ 0 → value types level ∈ outer)
    (formed : Preobject pool types height object) : object ∈ outer := by
  by_cases empty : kpair.π₂ object = ∅
  · rw [formed.contents_empty_iff.mp empty]
    exact closed.orderedPair (closed.natural zero_mem_ω) closed.empty
  · obtain ⟨levelIn, typed⟩ := formed.2.2 empty
    have typeIn : typeAt pool types (kpair.π₁ object) ∈ outer := by
      by_cases raw : kpair.π₁ object = 0
      · rw [raw, typeAt_zero]
        exact closed.subsets pool poolIn _ (fun atom member => ((Pool.mem_atoms pool atom).mp member).1)
      · rw [typeAt_proper raw]
        exact earlier _ levelIn raw
    rw [formed.1]
    exact closed.orderedPair (closed.transitive.transitive _ heightIn _ levelIn)
      (closed.subsets _ typeIn _ typed)

noncomputable def preobjects (outer pool types height : V) : V :=
  sep outer (Preobject pool types height)
    (by
      let _ := preobject_defined (V := V)
      exact Language.DefinableRel₄.comp (P := Preobject)
        (Language.DefinableFunction.const pool) (Language.DefinableFunction.const types)
        (Language.DefinableFunction.const height) (Language.DefinableFunction.projection 0))

theorem mem_preobjects (outer pool types height object : V) :
    object ∈ preobjects outer pool types height ↔ object ∈ outer ∧ Preobject pool types height object := mem_sep_iff

end OpenTuring.SetTheory.Supported
