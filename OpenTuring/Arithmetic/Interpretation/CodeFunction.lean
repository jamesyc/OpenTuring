module
public import OpenTuring.Arithmetic.CodeFunction
public import OpenTuring.Arithmetic.Interpretation.AxStep

@[expose] public section
namespace OpenTuring.Arithmetic.Interpretation
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {Target : Language} [Target.Encodable] [Target.LORDefinable] (ι : Interp Target)

noncomputable def translationGraph : 𝚺ᴬ₁.Semisentence 2 :=
  .mkSigma “out source. ∃ b m j i, !qqBvarDef b 0 ∧ !(markAtDef ι) m b ∧
    !(CodedRelational.translateDef ℒₒᵣ (JRec.blueprint ι)) j b 1 source ∧ !(impGraph Target) i m j ∧ !qqAllDef out i”

theorem translation_defined {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] :
    𝚺ᴬ₁-Function₁ (kax (V := M) ι) via translationGraph ι :=
  .mk fun v => by
    simp [J,translationGraph,kax,jhat,(markAt_defined ι).iff,
      (CodedRelational.translate_defined (Source := ℒₒᵣ) (JRec.construction ι)).iff,imp.defined.iff]

/-- The uniform code map induced by an arithmetic interpretation into any effective language. -/
noncomputable def codeFunction : OpenTuring.Arithmetic.CodeFunction where
  graph := translationGraph ι
  f _ _ _ := kax ι
  defined _ _ _ := translation_defined ι

end OpenTuring.Arithmetic.Interpretation
