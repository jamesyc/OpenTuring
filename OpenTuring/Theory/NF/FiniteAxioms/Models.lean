module
public import OpenTuring.Theory.NF.FiniteAxioms.CoreConsequences
public import OpenTuring.Theory.NF.FiniteAxioms.Translation

/-! Bridge between ordinary first-order structures and the concrete finite
signature. This applies to all structures for the language, including those
whose native equality predicate identifies distinct elements. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms
open FFL FFL.FirstOrder

theorem satisfies_iff_models {A : Type u} [Nonempty A] (s : Signature A) :
    letI := structureOf s
    Satisfies s ↔ A↓[language] ⊧* theory := by
  let := structureOf s
  rw [satisfies_iff_sentences,models_theory_iff]
  rfl

theorem translate_consequence_of_derives
    (p : OpenTuring.Logic.Membership.Sentence)
    (proved : withCS.Derives p.formula) : theory ⊨ translate p := by
  apply consequence_iff.mpr
  intro A inhabited ambient modeled
  let s := signatureOf ambient
  have equal : structureOf s = ambient := structureOf_signatureOf ambient
  have satisfies : Satisfies s := by
    apply (satisfies_iff_models s).mpr
    rw [← equal] at modeled
    exact modeled
  have truth := translate_valid_of_derives satisfies p proved
  change @Semiformula.Evalb language A 0 ambient ![] (translate p)
  rw [← equal]
  exact truth

end OpenTuring.Theory.NF.FiniteAxioms
