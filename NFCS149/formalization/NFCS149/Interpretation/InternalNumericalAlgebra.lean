module
public import NFCS149.Interpretation.InternalNumericalGraphs
public import OpenTuring.Calculus.Applicative.FirstOrder.Numerical
public import OpenTuring.Calculus.Applicative.FirstOrder.NumericalEvaluation

/-! The actual numerical presentation in every Foundation PA model. Its
internal term evaluator has the literal finite applicative symbol coding and
uses one as the conventional free-parameter value. The ordinary algebra laws
come entirely from the six ordinary machine rows. -/
@[expose] public section
namespace NFCS149.Interpretation.InternalNumerical
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Calculus.Applicative
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

noncomputable def operations : FirstOrder.Operations V :=
  FirstOrder.rawOperations numericalSignature B H

noncomputable def operationGraphs : FirstOrder.OperationGraphs (operations (V := V)) where
  testerGraph := testerGraph
  substitutionGraph := substitutionGraph
  baseGraph := baseGraph
  constantGraph := constantGraph
  headerGraph := headerGraph
  appGraph := appGraph
  argumentGraph := argumentGraph
  tester_defined := tester_defined
  substitution_defined := substitution_defined
  base_defined := base_defined
  constant_defined := constant_defined
  header_defined := header_defined
  app_defined := app_defined
  argument_defined := argument_defined

noncomputable def presentation : FirstOrder.NumericalPresentation (V := V) where
  signature := numericalSignature
  base := B
  header := H
  base_positive := RowAlgebra.base_positive (s := primitive) (P := fun x => 0 < x) (R := Rel)
  header_positive x _ := RowAlgebra.header_positive (s := primitive) (P := fun x => 0 < x) (R := Rel) x
  algebra := operationGraphs.algebra
  compatible := operationGraphs.compatible (fun _ _ => False)

theorem positive_congruence : Splitting.Congruence (presentation (V := V)).signature.positiveSignature
    (fun x y => Rel x.val y.val) :=
  RowAlgebra.positive_congruence (s := primitive) (P := fun x => 0 < x) (R := Rel)

theorem positive_laws : Splitting.PositiveLaws (presentation (V := V)).signature.positiveSignature
    (fun x y => Rel x.val y.val) :=
  RowAlgebra.positive_laws (s := primitive) (P := fun x => 0 < x) (R := Rel)

theorem positive_proper (no_contradiction : ¬Generated (2 : V)) :
    Splitting.Proper (fun x y : {x : V // 0 < x} => Rel x.val y.val) :=
  RowAlgebra.proper (s := primitive) (P := fun x => 0 < x) (R := Rel)
    (fun related => no_contradiction (rel_zero_one_iff.mp related))

theorem internal_term_positive (term : Bootstrapping.Term V FirstOrder.language) :
    0 < (presentation (V := V)).algebra.eval FirstOrder.language 0 1 term.val :=
  (presentation (V := V)).termValue_positive term

end NFCS149.Interpretation.InternalNumerical
