module
public import OpenTuring.Arithmetic.OmegaZFC
public import OpenTuring.Calibration.Interpretation.Certificates
public import OpenTuring.Calibration.Interpretation.TranslationSemantics
public import OpenTuring.Calibration.Filters.FilterSatisfiability
public import OpenTuring.Theory.I3.Calibration.ArithmeticConsequences
public import OpenTuring.Theory.I3.OmegaCompleteness
public import OpenTuring.Theory.I3.EquationalConsistency

open OpenTuring.Logic.Membership
@[expose] public section

open OpenTuring.Theory.I3

namespace OpenTuring.Calibration

open OpenTuring.Calculus.RelationEquations

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic
open OpenTuring.Logic.FirstOrder.Expanded

theorem source_reads_pa {φ : ArithmeticSentence} (pa : 𝗣𝗔 ⊢ φ) :
    OpenTuring.Theory.I3.ZFCI3Provable (OpenTuring.Logic.FirstOrder.readArithmetic φ) := by
  apply OpenTuring.Theory.I3.provable_of_omega_models (OpenTuring.Logic.FirstOrder.readArithmetic_closed φ)
  intro _ _ _ _ env D
  exact (OpenTuring.Logic.FirstOrder.readArithmetic_eval D φ env).mpr (Theory.Proof.sound pa D.models_peano)

theorem graphTheory_proves_translation {φ : ArithmeticSentence}
    (source : OpenTuring.Theory.I3.ZFCI3Provable (OpenTuring.Logic.FirstOrder.readArithmetic φ)) :
    graphTheory ⊢ translatedSentence φ := by
  apply Theory.Proof.complete
  apply consequence_iff_eq.mpr
  intro A inhabited sourceGraph eq model
  let graphs := graphTheory_has_operations model
  letI : Tarski.Structure FilterLanguage A := OpenTuring.FirstOrder.Relationalization.restoreStructure graphs
  letI : Tarski.Structure.Eq FilterLanguage A := OpenTuring.FirstOrder.Relationalization.restoreStructure_eq graphs
  have restored : @OpenTuring.FirstOrder.Relationalization.graphStructure FilterLanguage A (OpenTuring.FirstOrder.Relationalization.restoreStructure graphs) = sourceGraph :=
    OpenTuring.FirstOrder.Relationalization.restoreStructure_relational graphs
  obtain ⟨C,inhabited,sourceModel⟩ := source_model_of_filterTheory (filterTheory_of_graph model)
  let env := fun _ : Nat => Classical.choice inhabited
  have zfc := sourceModel.zfc
  obtain ⟨w,omega⟩ := zfc.zf.omega env
  let D : OmegaDomain (OpenTuring.Logic.FirstOrder.Expanded.zfcExpansion zfc) inhabited := ⟨w,omega⟩
  obtain ⟨rep,_⟩ := C.asPoint_onto (env 0)
  obtain ⟨Γ,axioms,proof⟩ := source
  have reads : OpenTuring.Logic.Membership.eval C.mem (OpenTuring.Logic.FirstOrder.readArithmetic φ) env :=
    OpenTuring.Logic.Membership.sound C.mem proof env (fun p hp => sourceModel p (axioms p hp) env)
  have truth := (OpenTuring.Logic.FirstOrder.readArithmetic_eval D φ env).mp reads
  have checked := (translatedSentence_reads C D φ rep).mpr truth
  change @Semiformula.Evalb GraphLanguage A 0 (OpenTuring.FirstOrder.Relationalization.graphStructure (L := FilterLanguage) (A := A)) ![] (translatedSentence φ) at checked
  rw [restored] at checked
  exact checked

theorem arithmeticTheory_absorb {φ : ArithmeticSentence}
    (proved : OpenTuring.Theory.I3.ZFCI3Provable (OpenTuring.Logic.FirstOrder.readArithmetic φ)) : arithmeticTheory ⊢ φ :=
  arithmeticTheory_admits (graphTheory_proves_translation proved)

theorem arithmeticTheory_extends_pa : 𝗣𝗔 ⪯ arithmeticTheory :=
  FFL.Entailment.weakerThan_iff.mpr fun pa => arithmeticTheory_absorb (source_reads_pa pa)

theorem arithmeticTheory_consistent (source : OpenTuring.Theory.I3.ZFCI3Consistent) :
    FFL.Entailment.Consistent arithmeticTheory := by
  have unproved := equational_underivability_of_consistency source
  obtain ⟨A,nonempty,structure',equal,model⟩ :=
    satisfiable_iff_eq.mp (filter_satisfiable_of_underivability unproved)
  letI : Nonempty A := nonempty
  letI : Tarski.Structure FilterLanguage A := structure'
  letI : Tarski.Structure.Eq FilterLanguage A := equal
  letI : Tarski.Structure GraphLanguage A := OpenTuring.FirstOrder.Relationalization.graphStructure (L := FilterLanguage)
  have typedModel : A↓[GraphLanguage] ⊧* graphTheory := graphTheory_of_filter model
  obtain ⟨C,inh,sourceModel⟩ := source_model_of_filterTheory model
  let env := fun _ : Nat => Classical.choice inh
  have zfc := sourceModel.zfc
  obtain ⟨w,omega⟩ := zfc.zf.omega env
  let D : OmegaDomain (OpenTuring.Logic.FirstOrder.Expanded.zfcExpansion zfc) inh := ⟨w,omega⟩
  obtain ⟨rep,_⟩ := C.asPoint_onto (env 0)
  letI : D.Points↓[ℒₒᵣ] ⊧* arithmeticTheory := by
    apply (OpenTuring.Arithmetic.Interpretation.Companion.presentation filterInterpretation graphTheory).models_iff D.Points |>.mpr
    apply models_theory_iff.mpr
    intro φ derived
    exact (translatedSentence_reads C D φ rep).mp (Theory.Proof.sound derived typedModel)
  exact FFL.FirstOrder.consistent_of_model arithmeticTheory D.Points

end OpenTuring.Calibration
