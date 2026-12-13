module
public import OpenTuring.Calibration.Interpretation.GraphTranslation
@[expose] public section

namespace OpenTuring.Calibration

open OpenTuring.Calculus.RelationEquations

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Arithmetic.Interpretation

/-- A certificate is a graph-theory proof of the translated sentence.
Craig padding keeps this witness bounded by the coded arithmetic axiom. -/
noncomputable abbrev graphCertificateFormulaFor (config : FilterTheoryConfig) :=
  Companion.certificateFormula filterInterpretation (graphTheoryFor config)

theorem graphCertificate_definedFor (config : FilterTheoryConfig)
    {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] :
    𝚫ᴬ₁-Relation (fun source evidence : M => Proof (graphTheoryFor config) evidence (kax filterInterpretation source))
      via graphCertificateFormulaFor config :=
  Companion.certificate_defined filterInterpretation (graphTheoryFor config)

noncomputable abbrev graphCertificatesFor (config : FilterTheoryConfig) :=
  Companion.certificates filterInterpretation (graphTheoryFor config)
noncomputable abbrev arithmeticTheoryFor (config : FilterTheoryConfig) :=
  Companion.theory filterInterpretation (graphTheoryFor config)
abbrev admittedCertificateFor (config : FilterTheoryConfig) :=
  Companion.admitted_certificate filterInterpretation (graphTheoryFor config)

theorem arithmeticTheoryFor_admits (config : FilterTheoryConfig) {φ : ArithmeticSentence}
    (translated : graphTheoryFor config ⊢ translatedSentence φ) :
    arithmeticTheoryFor config ⊢ φ :=
  Companion.theory_admits filterInterpretation (graphTheoryFor config) translated

noncomputable abbrev graphCertificateFormula := graphCertificateFormulaFor precedingFilterTheory
abbrev graphCertificate_defined := @graphCertificate_definedFor precedingFilterTheory
noncomputable abbrev graphCertificates := graphCertificatesFor precedingFilterTheory
noncomputable abbrev arithmeticTheory := arithmeticTheoryFor precedingFilterTheory
abbrev admitted_certificate := admittedCertificateFor precedingFilterTheory
abbrev arithmeticTheory_admits := @arithmeticTheoryFor_admits precedingFilterTheory

end OpenTuring.Calibration
