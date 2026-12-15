module
public import OpenTuring.SetTheory.Supported.InverseRelation

/-! Distinguished, alternate, and raw extensions of an actual preobject.
The empty code is characterized by every proper-level empty extension. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order

def objectExtensionDef : SetTheorySemisentence 6 :=
  f“out pool books decoders object level.
    (level = !kpair.π₁.dfn object ∧ out = !kpair.π₂.dfn object) ∨
    (level ≠ !kpair.π₁.dfn object ∧
      ((!Pool.zeroDef level ∧ !Pool.zeroDef out) ∨
       (¬!Pool.zeroDef level ∧ !alternateDef out pool books
         (!value.dfn decoders (!kpair.π₁.dfn object)) (!kpair.π₁.dfn object) level (!kpair.π₂.dfn object))))”

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def objectExtension (pool books decoders object level : V) : V := by
  classical
  exact if level = kpair.π₁ object then kpair.π₂ object else if level = 0 then ∅ else
    alternate pool books (value decoders (kpair.π₁ object)) (kpair.π₁ object) level (kpair.π₂ object)

theorem objectExtension_defines : Defined
    (fun v : Fin 6 → V => v 0 = objectExtension (v 1) (v 2) (v 3) (v 4) (v 5)) objectExtensionDef :=
  .mk fun v => by
    classical
    by_cases distinguished : v 5 = kpair.π₁ (v 4)
    · simp [objectExtensionDef, kpair.π₁.defined.iff, kpair.π₂.defined.iff, objectExtension, distinguished]
    · by_cases raw : v 5 = 0
      · have other : (∅ : V) ≠ kpair.π₁ (v 4) := by simpa only [raw, zero_def] using distinguished
        simp [objectExtensionDef, kpair.π₁.defined.iff, kpair.π₂.defined.iff, Pool.zeroDef_defines.iff,
          objectExtension, other, raw, zero_def]
      · simp [objectExtensionDef, kpair.π₁.defined.iff, kpair.π₂.defined.iff, Pool.zeroDef_defines.iff,
          value.defined.iff, alternate_defines.iff, objectExtension, distinguished, raw,
          Semiformula.eval_nestFormulae, Matrix.vecForall_iff, Matrix.empty_eq, Fin.forall_fin_succ]
        constructor
        · intro h
          exact h _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl
        · intro h
          rintro _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl
          exact h

@[simp] theorem objectExtension_distinguished (pool books decoders object : V) :
    objectExtension pool books decoders object (kpair.π₁ object) = kpair.π₂ object := by
  simp [objectExtension]

theorem objectExtension_alternate {pool books decoders object level : V}
    (different : level ≠ kpair.π₁ object) (proper : level ≠ 0) :
    objectExtension pool books decoders object level =
      alternate pool books (value decoders (kpair.π₁ object)) (kpair.π₁ object) level (kpair.π₂ object) := by
  simp [objectExtension, different, proper]

@[simp] theorem objectExtension_empty (pool books decoders level : V) :
    objectExtension pool books decoders (emptyPreobject : V) level = ∅ := by
  classical
  by_cases raw : level = 0 <;> simp [objectExtension, emptyPreobject, raw, alternate_empty]

theorem objectExtension_empty_iff {order : DefinableGlobalWellOrder V}
    {pool types books decoders height object level : V} (closed : ClosedPool order pool)
    (heightIn : height ∈ pool) (levelIn : level ∈ pool) (proper : level ≠ 0)
    (codes : ∀ beta ∈ height, beta ≠ 0 → value books beta ⊆ pool)
    (decoding : ∀ beta ∈ height, Decoding pool books beta (typeAt pool types beta) (value decoders beta))
    (formed : Preobject pool types height object) :
    objectExtension pool books decoders object level = ∅ ↔ object = emptyPreobject := by
  constructor
  · intro empty
    apply formed.contents_empty_iff.mp
    by_contra nonempty
    have typed := formed.2.2 nonempty
    by_cases distinguished : level = kpair.π₁ object
    · rw [distinguished, objectExtension_distinguished] at empty
      exact nonempty empty
    · rw [objectExtension_alternate distinguished proper] at empty
      have populated := alternate_nonempty closed (closed.transitive.transitive _ heightIn _ typed.1)
        levelIn (codes _ typed.1) (decoding _ typed.1) typed.2 (ne_empty_iff_isNonempty.mp nonempty)
      exact (ne_empty_iff_isNonempty.mpr populated) empty
  · intro same
    rw [same, objectExtension_empty]

end OpenTuring.SetTheory.Supported
