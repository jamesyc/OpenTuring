module
public import NF130.Interpretation.Values
public import OpenTuring.Theory.NF.ApplicativeAlgebra
public import OpenTuring.Theory.NF.FiniteCardinal.Chart
public import OpenTuring.Theory.NF.Completeness

/-! A proof of the six-row alarm refutes pure NF. This uses ordinary
model existence, not an arithmetized transport of nonstandard codes. -/
@[expose] public section
namespace NF130.Interpretation
open OpenTuring.Theory.NF

theorem generated_ne_two_of_model {V : Type u} {E : V → V → Prop}
    (model : SetModel E) : ¬ Calculus.Generated 2 := by
  obtain ⟨app,⟨chart⟩⟩ := model.extensionalChart_exists
  obtain ⟨a,_,_⟩ := chart.algebra_exists model
  exact Values.generated_ne_two a

theorem generated_ne_two_of_consistent (h : Consistent) : ¬ Calculus.Generated 2 := by
  obtain ⟨V,E,_,model⟩ := countable_model_of_consistent h
  exact generated_ne_two_of_model model

theorem refutation_of_generated_two (h : Calculus.Generated 2) : Axiom.Derives .bot :=
  Classical.byContradiction (fun consistent => generated_ne_two_of_consistent consistent h)

end NF130.Interpretation
