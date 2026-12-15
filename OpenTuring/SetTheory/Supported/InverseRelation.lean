module
public import OpenTuring.SetTheory.Supported.AlternateInjectivity
public import OpenTuring.SetTheory.Supported.Preobjects

/-! The actual partial inverse of nonempty preobjects. Its functionality
is proved from labelled alternate extensions and the lower decoders. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs

def inverseDef : SetTheorySemisentence 7 :=
  f“pool types books decoders height source target.
    !preobjectDef pool types height source ∧ !preobjectDef pool types height target ∧
    ¬!Pool.zeroDef (!kpair.π₁.dfn source) ∧
    ¬!Pool.zeroDef (!kpair.π₂.dfn source) ∧ ¬!Pool.zeroDef (!kpair.π₂.dfn target) ∧
    !kpair.π₁.dfn target ≠ !kpair.π₁.dfn source ∧
    !alternateDef (!kpair.π₂.dfn source) pool books
      (!value.dfn decoders (!kpair.π₁.dfn target))
      (!kpair.π₁.dfn target) (!kpair.π₁.dfn source) (!kpair.π₂.dfn target)”

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def Inverse (pool types books decoders height source target : V) : Prop :=
  Preobject pool types height source ∧ Preobject pool types height target ∧
    kpair.π₁ source ≠ 0 ∧ kpair.π₂ source ≠ ∅ ∧ kpair.π₂ target ≠ ∅ ∧
    kpair.π₁ target ≠ kpair.π₁ source ∧
    kpair.π₂ source = alternate pool books (value decoders (kpair.π₁ target))
      (kpair.π₁ target) (kpair.π₁ source) (kpair.π₂ target)

theorem inverse_defines : Defined
    (fun v : Fin 7 → V => Inverse (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) inverseDef :=
  .mk fun v => by
    simp [inverseDef, preobject_defines.iff, Pool.zeroDef_defines.iff,
      kpair.π₁.defined.iff, kpair.π₂.defined.iff, value.defined.iff, alternate_defines.iff,
      Semiformula.eval_nestFormulae, Matrix.vecForall_iff, Matrix.empty_eq, Fin.forall_fin_succ,
      Inverse, zero_def]
    constructor
    · rintro ⟨source, target, proper, sourcePopulated, targetPopulated, different, spec⟩
      exact ⟨source _ _ _ _ rfl rfl rfl rfl, target _ _ _ _ rfl rfl rfl rfl,
        proper, sourcePopulated, targetPopulated, different,
        spec _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl⟩
    · rintro ⟨source, target, proper, sourcePopulated, targetPopulated, different, spec⟩
      refine ⟨?_, ?_, proper, sourcePopulated, targetPopulated, different, ?_⟩
      · rintro _ _ _ _ rfl rfl rfl rfl
        exact source
      · rintro _ _ _ _ rfl rfl rfl rfl
        exact target
      · rintro _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl
        exact spec

theorem inverse_defined (pool types books decoders height : V) :
    ℒₛₑₜ-relation[V] (Inverse pool types books decoders height) := by
  apply Language.Definable.substitution (f := ![fun _ => pool, fun _ => types, fun _ => books,
    fun _ => decoders, fun _ => height, fun v : Fin 2 → V => v 0, fun v => v 1])
    inverse_defines.to_definable
  simp only [Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]
  exact ⟨Language.DefinableFunction.const _, Language.DefinableFunction.const _,
    Language.DefinableFunction.const _, Language.DefinableFunction.const _,
    Language.DefinableFunction.const _, Language.DefinableFunction.projection _,
    Language.DefinableFunction.projection _, fun i => Fin.elim0 i⟩

namespace Inverse

theorem source {pool types books decoders height current previous : V}
    (step : Inverse pool types books decoders height current previous) : Preobject pool types height current := step.1

theorem target {pool types books decoders height current previous : V}
    (step : Inverse pool types books decoders height current previous) : Preobject pool types height previous := step.2.1

theorem source_nonempty {pool types books decoders height current previous : V}
    (step : Inverse pool types books decoders height current previous) : kpair.π₂ current ≠ ∅ := step.2.2.2.1

theorem target_nonempty {pool types books decoders height current previous : V}
    (step : Inverse pool types books decoders height current previous) : kpair.π₂ previous ≠ ∅ := step.2.2.2.2.1

theorem specification {pool types books decoders height current previous : V}
    (step : Inverse pool types books decoders height current previous) :
    kpair.π₂ current = alternate pool books (value decoders (kpair.π₁ previous))
      (kpair.π₁ previous) (kpair.π₁ current) (kpair.π₂ previous) := step.2.2.2.2.2.2

theorem unique {order : DefinableGlobalWellOrder V}
    {pool types books decoders height current first second : V}
    (closed : ClosedPool order pool) (heightIn : height ∈ pool)
    (codes : ∀ level ∈ height, level ≠ 0 → value books level ⊆ pool)
    (decoding : ∀ level ∈ height, Decoding pool books level (typeAt pool types level) (value decoders level))
    (one : Inverse pool types books decoders height current first)
    (two : Inverse pool types books decoders height current second) : first = second := by
  obtain ⟨object, objectIn⟩ := (eq_empty_or_isNonempty (kpair.π₂ current)).resolve_left one.source_nonempty
  have sameLevel := alternate_type_unique closed (one.specification ▸ objectIn) (two.specification ▸ objectIn)
  have firstTyped := one.target.2.2 one.target_nonempty
  have secondTyped := two.target.2.2 two.target_nonempty
  have currentTyped := one.source.2.2 one.source_nonempty
  have sameContents : kpair.π₂ first = kpair.π₂ second := by
    apply alternate_injective closed
      (closed.transitive.transitive _ heightIn _ firstTyped.1)
      (closed.transitive.transitive _ heightIn _ currentTyped.1)
      (codes _ firstTyped.1) (decoding _ firstTyped.1) firstTyped.2
      (by simpa only [sameLevel] using secondTyped.2)
    exact one.specification.symm.trans (by simpa only [sameLevel] using two.specification)
  rw [one.target.1, two.target.1, sameLevel, sameContents]

theorem not_raw {pool types books decoders height current previous : V}
    (raw : kpair.π₁ current = 0) : ¬Inverse pool types books decoders height current previous :=
  fun step => step.2.2.1 raw

theorem not_empty {pool types books decoders height previous : V} :
    ¬Inverse pool types books decoders height (emptyPreobject : V) previous := by
  apply not_raw
  simp [emptyPreobject]

theorem not_literal {pool types books decoders height label previous : V} :
    ¬Inverse pool types books decoders height (literal pool label) previous :=
  not_raw (literal_level pool label)

end Inverse
end OpenTuring.SetTheory.Supported
