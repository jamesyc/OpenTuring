module
public import OpenTuring.Theory.NF.FinitePresentation.WK.Proofs
public import OpenTuring.Theory.NF.FinitePresentation.Foundation.Cantorian
public import OpenTuring.Theory.NF.FiniteAxioms.Models

/-! Fixed ordinary WK40 derivations for the separately adjoined CS theory. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FinitePresentation.WK
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

theorem csAxiom_valid {A : Type u} {s : FiniteAxioms.Signature A}
    (core : FiniteAxioms.CoreLaws s) (cs : FiniteAxioms.CantorianLaws s)
    (p : SetTheorySentence) (member : p ∈ Foundation.withCStheory) :
    @Semiformula.Evalb FiniteAxioms.language A 0 (FiniteAxioms.structureOf s) ![] (translate p) := by
  let := quotientMembership core
  let : Nonempty core.Space := core.nfModel.nonempty
  exact (translate_eval core p).mpr
    ((Foundation.models_withCStheory_iff.mpr (cs.nfCSModel core)).models _ member)

theorem csAxiom_consequence (p : SetTheorySentence) (member : p ∈ Foundation.withCStheory) :
    FiniteAxioms.theory ⊨ translate p := by
  apply consequence_iff.mpr
  intro A inhabited ambient modeled
  let s := FiniteAxioms.signatureOf ambient
  have same : FiniteAxioms.structureOf s = ambient := FiniteAxioms.structureOf_signatureOf ambient
  have satisfies : FiniteAxioms.Satisfies s := by
    apply (FiniteAxioms.satisfies_iff_models s).mpr
    rw [←same] at modeled
    exact modeled
  obtain ⟨core,cs⟩ := (FiniteAxioms.satisfies_iff_laws s).mp satisfies
  have truth := csAxiom_valid core cs p member
  change @Semiformula.Evalb FiniteAxioms.language A 0 ambient ![] (translate p)
  rw [←same]
  exact truth

noncomputable def csAxiomProof (p : SetTheorySentence) (member : p ∈ Foundation.withCStheory) :
    FiniteAxioms.theory.Proof (translate p) :=
  Classical.choice (Theory.Proof.small_complete (csAxiom_consequence p member))

end OpenTuring.Theory.NF.FinitePresentation.WK
