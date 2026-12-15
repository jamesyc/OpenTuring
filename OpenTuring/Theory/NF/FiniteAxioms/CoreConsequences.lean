module
public import OpenTuring.Theory.NF.FiniteAxioms.CoreModels
public import OpenTuring.Theory.NF.FiniteAxioms.CoreTranslation

/-! Semantic consequence in the pure twenty-two-clause theory. This bridge
requires neither the optional Cantorian interpretation nor LK completeness. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms
open FFL FFL.FirstOrder

theorem translate_consequence_of_nf_derives
    (p : OpenTuring.Logic.Membership.Sentence)
    (proved : OpenTuring.Theory.NF.Axiom.Derives p.formula) :
    coreTheory ⊨ translate p := by
  apply consequence_iff.mpr
  intro A inhabited ambient modeled
  let s := signatureOf ambient
  have equal : structureOf s = ambient := structureOf_signatureOf ambient
  have satisfies : CoreSatisfies s := by
    apply (coreSatisfies_iff_models s).mpr
    rw [← equal] at modeled
    exact modeled
  have truth := translate_valid_of_nf_derives satisfies p proved
  change @Semiformula.Evalb language A 0 ambient ![] (translate p)
  rw [← equal]
  exact truth

end OpenTuring.Theory.NF.FiniteAxioms
