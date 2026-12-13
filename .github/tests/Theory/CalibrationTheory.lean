module
import OpenTuring.Calibration.Interpretation.RelationalTheory

open FFL FFL.FirstOrder OpenTuring.Calibration

example : precedingFilterTheory.equations = OpenTuring.Calculus.RelationEquations.Manifest.preceding := rfl
example : filterTheory = precedingFilterTheory.theory := rfl
example : graphTheory = graphTheoryFor precedingFilterTheory := rfl

example : filterTheory = 𝗘𝗤 FilterLanguage ∪
    {p | p ∈ filterSentence :: OpenTuring.Calculus.RelationEquations.Manifest.preceding.map equationSentence} := rfl

example : graphTheory = (𝗘𝗤 GraphLanguage ∪ operationAxioms) ∪
    {p | p ∈ markerExists ::
      (filterSentence :: OpenTuring.Calculus.RelationEquations.Manifest.preceding.map equationSentence).map OpenTuring.FirstOrder.Relationalization.graphFormula} := rfl

-- The original predicates precede the new operation graphs at each arity.
example : (graphSymbols 1).length = 8 ∧ (graphSymbols 2).length = 5 ∧
    (graphSymbols 3).length = 2 ∧ (graphSymbols 4).length = 1 := by decide

example : Encodable.encode (α := GraphLanguage.Rel 1) (.relation .chosen) = 0 := by decide
example : Encodable.encode (α := GraphLanguage.Rel 1) (.operation (.constant .I)) = 7 := by decide
example : Encodable.encode (α := GraphLanguage.Rel 2) (.relation .equal) = 0 := by decide
example : Encodable.encode (α := GraphLanguage.Rel 2) (.operation .converse) = 4 := by decide
example : Encodable.encode (α := GraphLanguage.Rel 4) (.operation .node) = 0 := by decide

example (config : FilterTheoryConfig) : Set.Finite (graphTheoryFor config) :=
  graphTheoryFor_finite config

private def withoutEquations : FilterTheoryConfig where
  selection := filterSentenceFor chosenOp .J .D
  equations := []

example : withoutEquations.axioms = [filterSentenceFor chosenOp .J .D] := rfl
example : markerExists ∈ graphTheoryFor withoutEquations := Or.inr List.mem_cons_self

open FFL.FirstOrder.Arithmetic

example : GraphLanguage.IsRel (2 : Nat) 4 := by
  change ℕ ⊧/![2, 4] graphRelationRecognition.formula.val
  exact graphRelationRecognition.recognizes_code.mp ⟨.operation .converse, by decide⟩
