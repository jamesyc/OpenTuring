module
public import NFCS149.Interpretation.Values
public import OpenTuring.Theory.NF.ApplicativeCantorian
public import OpenTuring.Theory.NF.ApplicativeAlgebra
public import OpenTuring.Theory.NF.FiniteCardinal.Chart
public import OpenTuring.Theory.NF.CantorianCompleteness

/-! The full upper interpretation from NF plus full Cantorian Sets.
The pure-NF internal chart, ordinary algebra, Cantorian diagonal and common
numerical value assignment are constructed by reusable library theorems. The
external consistency implication uses the existing Henkin completeness proof.
This is not the reverse PA-internal refutation reduction.
-/
@[expose] public section

namespace NFCS149.Interpretation
open OpenTuring.Calculus.Applicative
open OpenTuring.Theory.NF

/-- All seven source rows are sound in an NF+CS applicative chart. The CS
selector is obtained from the model's stratified comprehension and full CS. -/
theorem generated_ne_two_of_nf_chart {V : Type u} {E : V → V → Prop}
    (model : SetModel E) (a : Algebra V) (chart : ApplicativeChart E a.app)
    (cs : OpenTuring.SetTheory.Cantorian.Axiom E)
    (test_defined : Definable E raisingTypes (fun args => a.test (args 0) = args 1)) :
    ¬ NFCS149.Calculus.Generated 2 :=
  Values.generated_ne_two_of_graphs a
    (chart.singleton_case model a.base a.failure)
    (OpenTuring.Theory.NF.Selector.range_readback a.toSelector model chart cs test_defined)

/-- The ordinary algebra, its tester definability, and the Cantorian diagonal
are all derived from the displayed NF+CS model and internal extensional chart.
Existence of that chart in pure NF remains a separate prerequisite. -/
theorem generated_ne_two_of_nf_extensionalChart {V : Type u} {E : V → V → Prop}
    {app : V → V → V} (model : SetModel E) (chart : ExtensionalChart E app)
    (cs : OpenTuring.SetTheory.Cantorian.Axiom E) : ¬ NFCS149.Calculus.Generated 2 := by
  obtain ⟨a,same,test_defined⟩ := chart.algebra_exists model
  have representation : ApplicativeChart E a.app := by
    rw [same]
    exact chart.toApplicativeChart
  exact generated_ne_two_of_nf_chart model a representation cs test_defined

/-- Every model of the exact NF+CS theory excludes the numerical alarm. The
applicative chart is constructed from pure NF, including its Infinity theorem. -/
theorem generated_ne_two_of_csModel {V : Type u} {E : V → V → Prop}
    (model : CSModel E) : ¬ NFCS149.Calculus.Generated 2 := by
  obtain ⟨app,⟨chart⟩⟩ := model.toSetModel.extensionalChart_exists
  exact generated_ne_two_of_nf_extensionalChart model.toSetModel chart model.cantorianSets

/-- The upper consistency transfer is proved for the actual NF+CS theory,
without a model-existence or applicative-chart premise. -/
theorem generated_ne_two_of_consistent
    (consistent : OpenTuring.Logic.Membership.Theory.Consistent withCS) :
    ¬ NFCS149.Calculus.Generated 2 := by
  obtain ⟨V,E,_,model⟩ := countable_csModel_of_consistent consistent
  exact generated_ne_two_of_csModel model

/-- An actual numerical alarm would refute the exact NF+CS theory. This is an
external implication between existence of proofs, not a claimed PA-verified
primitive-recursive transformation of their codes. -/
theorem refutation_of_generated_two (proof : NFCS149.Calculus.Generated 2) :
    OpenTuring.Logic.Membership.Theory.Derives withCS .bot := by
  classical
  apply Classical.byContradiction
  intro consistent
  exact generated_ne_two_of_consistent consistent proof

end NFCS149.Interpretation
