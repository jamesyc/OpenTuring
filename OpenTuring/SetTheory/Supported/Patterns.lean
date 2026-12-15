module
public import OpenTuring.SetTheory.Supported.SupportedObjects
public import OpenTuring.SetTheory.Supported.SmallLowerTuples
public import OpenTuring.SetTheory.Supported.DecoderImages

/-! Small patterns are actual separated sets of descriptor codes, paired
with the distinguished level. Their bounds use only closed-pool operations. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

def patternEntriesDef : SetTheorySemisentence 6 :=
  f“out small pool books decoders object. ∀ pair, pair ∈ out ↔ pair ∈ small ∧
    !descriptorPairDef pool books (!kpair.π₁.dfn object) pair ∧
    ∃ x ∈ !kpair.π₂.dfn object, !kpair.dfn pair x ∈ !value.dfn decoders (!kpair.π₁.dfn object)”

def patternDef : SetTheorySemisentence 6 :=
  f“out small pool books decoders object. ∃ entries,
    !patternEntriesDef entries small pool books decoders object ∧ out = !kpair.dfn (!kpair.π₁.dfn object) entries”

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def patternEntries (small pool books decoders object : V) : V :=
  sep small (fun pair => DescriptorPair pool books (kpair.π₁ object) pair ∧
    ∃ x ∈ kpair.π₂ object, (⟨pair, x⟩ₖ : V) ∈ value decoders (kpair.π₁ object)) (by
      let _ := descriptorPair_defined (V := V)
      definability)

theorem mem_patternEntries {small pool books decoders object pair : V} :
    pair ∈ patternEntries small pool books decoders object ↔ pair ∈ small ∧
      DescriptorPair pool books (kpair.π₁ object) pair ∧
        ∃ x ∈ kpair.π₂ object, (⟨pair, x⟩ₖ : V) ∈ value decoders (kpair.π₁ object) := mem_sep_iff

theorem patternEntries_pair {small pool books decoders object code tuple : V} :
    (⟨code, tuple⟩ₖ : V) ∈ patternEntries small pool books decoders object ↔
      (⟨code, tuple⟩ₖ : V) ∈ small ∧ Descriptor pool books (kpair.π₁ object) code tuple ∧
        ∃ x ∈ kpair.π₂ object, (⟨(⟨code, tuple⟩ₖ : V), x⟩ₖ : V) ∈ value decoders (kpair.π₁ object) := by
  simp only [mem_patternEntries, DescriptorPair, kpair.π₁_kpair, kpair.π₂_kpair, true_and]

theorem patternEntries_defines :
    ℒₛₑₜ-function₅[V] (patternEntries : V → V → V → V → V → V) via patternEntriesDef :=
  .mk fun v => by
    change patternEntriesDef.Evalb v ↔ v 0 = patternEntries (v 1) (v 2) (v 3) (v 4) (v 5)
    rw [mem_ext_iff]
    simp [patternEntriesDef, descriptorPair_defines.iff, kpair.π₁.defined.iff,
      kpair.π₂.defined.iff, kpair.defined.iff, value.defined.iff, mem_patternEntries]

noncomputable def pattern (small pool books decoders object : V) : V :=
  ⟨kpair.π₁ object, patternEntries small pool books decoders object⟩ₖ

@[simp] theorem pattern_level (small pool books decoders object : V) :
    kpair.π₁ (pattern small pool books decoders object) = kpair.π₁ object := kpair.π₁_kpair ..

theorem pattern_defines : ℒₛₑₜ-function₅[V] (pattern : V → V → V → V → V → V) via patternDef :=
  .mk fun v => by
    simp [patternDef, patternEntries_defines.iff, kpair.π₁.defined.iff, kpair.defined.iff,
      Semiformula.eval_nestFormulae, Matrix.vecForall_iff, Matrix.empty_eq, Fin.forall_fin_succ, pattern]
    constructor
    · rintro ⟨entries, reads, shape⟩
      exact (reads _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl) ▸ shape
    · intro shape
      refine ⟨patternEntries (v 1) (v 2) (v 3) (v 4) (v 5), ?_, shape⟩
      rintro _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl
      rfl

theorem pattern_defined (small pool books decoders : V) : ℒₛₑₜ-function₁[V] (pattern small pool books decoders) := by
  apply Language.Definable.substitution (f := ![fun v : Fin 2 → V => v 0, fun _ => small, fun _ => pool,
    fun _ => books, fun _ => decoders, fun v => v 1]) pattern_defines.to_definable
  simp only [Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]
  exact ⟨Language.DefinableFunction.projection _, Language.DefinableFunction.const _,
    Language.DefinableFunction.const _, Language.DefinableFunction.const _,
    Language.DefinableFunction.const _, Language.DefinableFunction.projection _, fun i => Fin.elim0 i⟩

theorem pattern_equal {small pool books decoders first second : V} :
    pattern small pool books decoders first = pattern small pool books decoders second ↔
      kpair.π₁ first = kpair.π₁ second ∧
        patternEntries small pool books decoders first = patternEntries small pool books decoders second := by
  constructor
  · exact fun same => kpair_inj same
  · rintro ⟨levels, entries⟩
    exact congrArg₂ kpair levels entries

theorem pattern_in_pool {order : DefinableGlobalWellOrder V} {small next pool books decoders object : V}
    (closed : ClosedPool order next) (smallIn : small ∈ next) (levelIn : kpair.π₁ object ∈ next) :
    pattern small pool books decoders object ∈ next :=
  closed.orderedPair levelIn (closed.subsets small smallIn _ (fun _ member => (mem_patternEntries.mp member).1))

end OpenTuring.SetTheory.Supported
