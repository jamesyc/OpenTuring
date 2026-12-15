module
public import OpenTuring.Theory.NFU.Definability
public import OpenTuring.SetTheory.Membership.Bisimulation

/-! Stratified induction along an internally well-founded relation. The
counterexample collection is an actual comprehension set; no external
well-foundedness of the model is required. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.SetModel
open OpenTuring.SetTheory.Membership
open NF (Definable)
variable {V : Type u} {S : V → Prop} {E R : V → V → Prop}

theorem wellFounded_induction (model : SetModel S E) (founded : InternallyWellFounded E R)
    {P : V → Prop} (defined : Definable E (fun _ : Fin 1 => 0) (fun args => P (args 0)))
    (step : ∀x, (∀y, R y x → P y) → P x) : ∀x, P x := by
  obtain ⟨counterexamples,_,spec⟩ := model.set_exists (P := fun x => ¬P x) defined.not
  exact founded.induction ⟨counterexamples,spec⟩ step

end OpenTuring.Theory.NFU.SetModel
