module
public import OpenTuring.Theory.NF.Graphs
public import OpenTuring.SetTheory.Membership.StratifiedFormulas.Graphs

/-! Interpret stratified predicates using the comprehension field of an NF model. -/
@[expose] public section

namespace OpenTuring.Theory.NF
open OpenTuring.Logic.Membership

namespace Definable
variable {V : Type u} {E : V → V → Prop}

/-- Exact NF comprehension for a unary predicate constructed by this API. -/
theorem set_exists (model : SetModel E) {P : V → Prop} {t : Int}
    (h : Definable E (fun _ : Fin 1 => t) (fun args => P (args 0))) :
    ∃ a, ∀ x, E x a ↔ P x := by
  obtain ⟨p, parameters, levels, typed, correct⟩ := h
  obtain ⟨a, spec⟩ := model.comprehension p ⟨_, typed⟩ parameters
  refine ⟨a, fun x => (spec x).trans ?_⟩
  have same : withParameters (fun _ : Fin 1 => x) parameters = pushValue parameters x := by
    funext i
    cases i <;> simp [withParameters, pushValue]
  simpa only [same] using correct (fun _ => x)

end Definable
end OpenTuring.Theory.NF
