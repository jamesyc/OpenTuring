module
import OpenTuring.ClassicalProof.Named.Tautology

open OpenTuring.ClassicalProof.Named

example (A : FOFormula) (Ax : FOFormula → Prop) : ND Ax [] (.imp A A) := by taut
