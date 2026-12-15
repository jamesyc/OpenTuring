module
import OTAxiomCheck
import OpenTuring.Theory.NF.FiniteAxioms.FixedAxiomInternalization
import OpenTuring.Theory.NF.FiniteAxioms.InternalIterates
import OpenTuring.Theory.NF.FiniteAxioms.BooleanDerivations
import OpenTuring.Theory.NF.FiniteAxioms.QuantifierDerivations
import OpenTuring.Theory.NF.FiniteAxioms.CantorianFixedProof
import OpenTuring.FirstOrder.TemplateProof

run_cmd OTAxiomCheck.check .exact OTAxiomCheck.standard [
  `OpenTuring.FirstOrder.FormulaInterpretation.derivation,
  `OpenTuring.FirstOrder.FormulaInterpretation.theoryProof,
  `OpenTuring.FirstOrder.PropositionalTemplate.derive,
  `OpenTuring.FirstOrder.FiniteInstanceProof.ofInstances,
  `OpenTuring.Theory.NF.FiniteAxioms.FixedAxiomDerivations.compile,
  `OpenTuring.Theory.NF.FiniteAxioms.FixedAxiomInternalization.proof_code,
  `OpenTuring.Theory.NF.FiniteAxioms.FixedAxiomInternalization.extensionality,
  `OpenTuring.FirstOrder.OpenProof.exsAntecedent,
  `OpenTuring.FirstOrder.InternalTermIteration.isSemiterm,
  `OpenTuring.FirstOrder.InternalTermIteration.preservation_iterate,
  `OpenTuring.Theory.NF.FiniteAxioms.BooleanDerivations.union,
  `OpenTuring.Theory.NF.FiniteAxioms.QuantifierDerivations.allSlice,
  `OpenTuring.Theory.NF.FiniteAxioms.QuantifierDerivations.rightCylinder,
  `OpenTuring.Theory.NF.FiniteAxioms.RelationRule.derivation,
  `OpenTuring.Theory.NF.FiniteAxioms.RelationRule.instantiate,
  `OpenTuring.Theory.NF.FiniteAxioms.InternalTerms.raise_equal,
  `OpenTuring.Theory.NF.FiniteAxioms.InternalTerms.relation_iterate_pair,
  `OpenTuring.Theory.NF.FiniteAxioms.CantorianFixedProof.proof_code]
