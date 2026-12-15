module
public import OpenTuring.Theory.NF.FinitePresentation.WK.Syntax
public import Foundation.FirstOrder.LK.Completeness.CounterModel

/-! Actual ordinary WK derivations for the fixed finite membership axioms.
Completeness selects this finite stock only. Later internal transport quotes
these actual derivations and handles arbitrary internal inference trees. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FinitePresentation.WK
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

theorem axiom_valid {A : Type u} {s : FiniteAxioms.Signature A}
    (core : FiniteAxioms.CoreLaws s) (p : SetTheorySentence) (member : p ∈ Foundation.theory) :
    @Semiformula.Evalb FiniteAxioms.language A 0 (FiniteAxioms.structureOf s) ![] (translate p) := by
  let := quotientMembership core
  let : Nonempty core.Space := core.nfModel.nonempty
  exact (translate_eval core p).mpr ((Foundation.models_theory_iff.mpr core.nfModel).models _ member)

theorem axiom_consequence (p : SetTheorySentence) (member : p ∈ Foundation.theory) :
    FiniteAxioms.coreTheory ⊨ translate p := by
  apply consequence_iff.mpr
  intro A inhabited ambient modeled
  let s := FiniteAxioms.signatureOf ambient
  have same : FiniteAxioms.structureOf s = ambient := FiniteAxioms.structureOf_signatureOf ambient
  have satisfies : FiniteAxioms.CoreSatisfies s := by
    apply (FiniteAxioms.coreSatisfies_iff_models s).mpr
    rw [←same] at modeled
    exact modeled
  have truth := axiom_valid ((FiniteAxioms.coreSatisfies_iff_laws s).mp satisfies) p member
  change @Semiformula.Evalb FiniteAxioms.language A 0 ambient ![] (translate p)
  rw [←same]
  exact truth

noncomputable def axiomProof (p : SetTheorySentence) (member : p ∈ Foundation.theory) :
    FiniteAxioms.coreTheory.Proof (translate p) :=
  Classical.choice (Theory.Proof.small_complete (axiom_consequence p member))

end OpenTuring.Theory.NF.FinitePresentation.WK
