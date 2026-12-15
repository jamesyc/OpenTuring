module
import OpenTuring.SetTheory.Classes.RecurrentPatternBounds

/-! Set-indexed recurrence bounds are independent of a named source theory. -/
set_option warningAsError true
assert_not_imported OpenTuring.Theory.NF.Semantics OpenTuring.Theory.NFU.Semantics
assert_not_imported OpenTuring.Theory.ZF.Axioms Foundation.FirstOrder.SetTheory.ZF.Model

open OpenTuring.SquareRepresentation
open OpenTuring.Calculus.RelationEquations
open OpenTuring.SetTheory.Membership
variable {A : Type} {V : Type} {M : Algebra A} (N : SquareContext M V)

example (b : A) (domain : V) : ∃bound, N.PatternBound b domain bound :=
  N.patternBound_exists b domain

example (b : A) (family : V) :
    ∃index, Ordinal N.mem index ∧ ∀domain, N.mem domain family →
      ∃pattern, N.TracePattern b domain pattern index ∧ N.RecurrentPattern b domain pattern :=
  N.recurrent_patterns_on_family b family

#print axioms OpenTuring.SquareRepresentation.SquareContext.recurrent_patterns_on_family
