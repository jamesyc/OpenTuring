module
import OpenTuring.ClassicalProof.Arithmetic.Syntax

open OpenTuring.ClassicalProof OpenTuring.ClassicalProof.Arithmetic

example {M : Type} [PAStructure M] [ArithmeticLaws M] (a : M) :
    PAStructure.add a PAStructure.zero = a := (inferInstance : ArithmeticLaws M).add_zero a

example {M : Type} [PAStructure M] {P Q : PAFormula → Prop}
    (h : FormulaInduction M Q) (included : ∀ φ, P φ → Q φ) :
    FormulaInduction M P := h.restrict included
