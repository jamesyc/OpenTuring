module
import OTAxiomCheck
import OpenTuring.Theory.NF.ApplicativeAlgebra
import OpenTuring.Theory.NF.ApplicativeCantorian
import OpenTuring.Theory.NF.CantorianCompleteness

/-! An external consistency-to-selector consumer. Chart construction is a
separate pure NF prerequisite; no diagonal equation is assumed. -/
set_option warningAsError true
assert_not_imported OpenTuring.Theory.NF.FiniteCardinal.Chart OpenTuring.Theory.NFU.Syntax
  OpenTuring.RegisterMachine.Basic Foundation.FirstOrder.Arithmetic.Basic

open OpenTuring.Logic.Membership
open OpenTuring.Theory.NF
open OpenTuring.Calculus.Applicative

example (consistent : Theory.Consistent withCS)
    (charts : ∀ (V : Type) (E : V → V → Prop), SetModel E →
      ∃ app, Nonempty (ExtensionalChart E app)) :
    ∃ (V : Type) (E : V → V → Prop) (a : Algebra V),
      CSModel E ∧ Nonempty (ApplicativeChart E a.app) ∧ ∀ f, ∃ w, a.toTester.Law f w := by
  obtain ⟨V, E, _, model⟩ := countable_csModel_of_consistent consistent
  obtain ⟨app, ⟨chart⟩⟩ := charts V E model.toSetModel
  obtain ⟨a, same, defined⟩ := chart.algebra_exists model.toSetModel
  have represented : ApplicativeChart E a.app := by
    rw [same]
    exact chart.toApplicativeChart
  exact ⟨V, E, a, model, ⟨represented⟩, OpenTuring.Theory.NF.Selector.diagonal_exists
    a.toSelector model.toSetModel represented model.cantorianSets defined⟩

run_cmd OTAxiomCheck.check .exact OTAxiomCheck.standard [
  `OpenTuring.Theory.NF.ExtensionalChart.algebra_exists,
  `OpenTuring.Theory.NF.Selector.diagonal_exists,
  `OpenTuring.Theory.NF.countable_csModel_of_consistent]
