module
import OTAxiomCheck
import OpenTuring.Theory.NF.FiniteAxioms.FiniteSatisfaction.Restriction

set_option warningAsError true
assert_not_imported OpenTuring.Theory.NFU.Syntax OpenTuring.Theory.NF.CantorianSets
  OpenTuring.RegisterMachine.Basic

run_cmd OTAxiomCheck.check .exact OTAxiomCheck.standard [
  `OpenTuring.Theory.NF.FiniteAxioms.Numerical.eval_congr_on_atoms,
  `OpenTuring.Theory.NF.FiniteAxioms.Numerical.clause_eval_congr,
  `OpenTuring.Theory.NF.FiniteAxioms.FiniteSatisfaction.satisfied_congr,
  `OpenTuring.Theory.NF.FiniteAxioms.FiniteSatisfaction.Satisfied.restrict,
  `OpenTuring.Theory.NF.FiniteAxioms.FiniteSatisfaction.sat_inter_cutoff,
  `OpenTuring.Theory.NF.FiniteAxioms.FiniteSatisfaction.exists_bounded_iff,
  `OpenTuring.Theory.NF.FiniteAxioms.FiniteSatisfaction.sat_empty_cutoff]

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.Theory.NF.FiniteAxioms
open OpenTuring.Theory.NF.FiniteAxioms.FiniteSatisfaction

example (c : Clause) : matrix? (Syntax.body c) = some (matrix (Syntax.body c)) :=
  Numerical.readOpen?_of_open _ (Syntax.body_open c)

example : matrix? (⊥ ⋎ (∃¹ ⊤) : Syntax.Body) = none := rfl

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Consume a larger witness through the syntactic checker interface and
obtain an actual bounded smaller witness. The cutoff need not be standard. -/
example {truth smaller larger : V} (included : smaller ⊆ larger)
    (satisfied : satDef.Evalb ![truth,larger]) :
    ∃ bounded ∈ ℘ smaller, satDef.Evalb ![bounded,smaller] := by
  obtain ⟨bounded,inside,valid⟩ := (exists_bounded_iff smaller).mpr
    ⟨truth,((sat_value truth larger).mp satisfied).mono_cutoff included⟩
  exact ⟨bounded,inside,(sat_value bounded smaller).mpr valid⟩
