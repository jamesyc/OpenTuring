module
public import OpenTuring.FirstOrder.FormulaInterpretation.Semantics
public import Foundation.FirstOrder.LK.Completeness.CounterModel

/-! Ordinary proof transfer from a semantic interpretation. Each target
model supplies an actual source model and a surjective template reading.
Completeness extracts an ordinary derivation of each translated theorem;
transport of nonstandard proof codes is a separate arithmetic construction. -/
@[expose] public section
namespace OpenTuring.FirstOrder.FormulaInterpretation
open FFL FFL.FirstOrder
variable {S T : Language} (interpretation : FormulaInterpretation S T)

structure InterpretedModel (sourceTheory : Theory S) {A : Type}
    (target : Tarski.Structure T A) where
  source : Tarski.SmallStruc S
  valid : source ⊧* sourceTheory
  reading : interpretation.Semantics source.struc target

variable {interpretation} {sourceTheory : Theory S} {targetTheory : Theory T}

theorem consequence_of_models
    (models : ∀ target : Tarski.SmallStruc T, target ⊧* targetTheory →
      Nonempty (interpretation.InterpretedModel sourceTheory target.struc))
    {p : Sentence S} (proved : sourceTheory ⊢ p) :
    targetTheory ⊨ interpretation.translate p := by
  intro target valid
  obtain ⟨source⟩ := models target valid
  have truth := (Theory.Proof.sound_small proved) source.valid
  change @Semiformula.Evalb T target.Dom 0 target.struc ![] (interpretation.translate p)
  apply (source.reading.formula_value p ![] Empty.elim).mpr
  have bound : source.reading.map ∘ (![] : Fin 0 → target.Dom) = ![] :=
    funext (fun i => Fin.elim0 i)
  have free : source.reading.map ∘ (Empty.elim : Empty → target.Dom) = Empty.elim :=
    funext (fun i => Empty.elim i)
  rw [bound,free]
  exact truth

theorem proof_of_models
    (models : ∀ target : Tarski.SmallStruc T, target ⊧* targetTheory →
      Nonempty (interpretation.InterpretedModel sourceTheory target.struc))
    {p : Sentence S} (proved : sourceTheory ⊢ p) :
    targetTheory ⊢ interpretation.translate p :=
  Theory.Proof.complete (consequence_of_models models proved)

end OpenTuring.FirstOrder.FormulaInterpretation
