module
public import OpenTuring.Arithmetic.OmegaZFC
public import OpenTuring.Calibration.Truth.InternalGraphSoundness
public import OpenTuring.Calibration.Interpretation.InternalTransport
public import OpenTuring.Calibration.Interpretation.InterpretationFacts
public import OpenTuring.Theory.I3.Calibration.ArithmeticTheoryModels
public import Foundation.FirstOrder.Incompleteness.StandardProvability

open OpenTuring.Logic.Membership
@[expose] public section

open OpenTuring.Theory.I3

namespace OpenTuring.Calibration

open OpenTuring.Calculus.RelationEquations

open OpenTuring.Logic.FirstOrder.Expanded
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding CodedGraph

theorem model_distinction_excludes_refutation
    {V : Type} {E G : V → V → Prop} {L : OpenTuring.SetTheory.Membership.ModelWithSchemas (OpenTuring.Logic.FirstOrder.ZFCModel E) E (Binary E G)} {inhabited : Nonempty V}
    (D : OmegaDomain L inhabited)
    (distinct : (TermWords.stagedAlgebra (M := D.Points)).constant .D ≠
      TermWords.stagedAlgebra.constant .J) :
    ¬Bootstrapping.Provable arithmeticTheory (^⊥ : D.Points) := by
  obtain ⟨P,model⟩ := CodedGraph.Presentation.of_distinction D distinct
  obtain ⟨truth⟩ := CodedGraph.TruthTable.exists_table D P
  exact fun bad => truth.no_refutation D model (graph_refutation_of_arithmetic interpretation_facts bad)

end OpenTuring.Calibration
