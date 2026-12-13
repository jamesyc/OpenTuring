module
public import OpenTuring.Theory.I3.Model
public import OpenTuring.Logic.Membership.Foundation.Extensions

/-! The I₃ sentence over an arbitrary Foundation set theory. -/
@[expose] public section
namespace OpenTuring.Theory.I3.Foundation
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

def withI3 (base : SetTheory) : SetTheory :=
  OpenTuring.Logic.Membership.Foundation.adjoinFoundation base ⟨i3Axiom, i3_closed⟩

theorem models_withI3_iff {V : Type u} [SetStructure V] [Nonempty V] (base : SetTheory) :
    V↓[ℒₛₑₜ] ⊧* withI3 base ↔ V↓[ℒₛₑₜ] ⊧* base ∧
      OpenTuring.Logic.FirstOrder.Internal.HasI3 (fun x y : V => x ∈ y) := by
  rw [withI3, OpenTuring.Logic.Membership.Foundation.models_adjoinFoundation_iff]
  exact and_congr Iff.rfl
    (OpenTuring.Logic.Membership.Theory.valid_iff_of_eval_iff (inferInstance : Nonempty V)
      (fun _ => OpenTuring.Logic.Membership.UncheckedSetFormula.holds_i3))

end OpenTuring.Theory.I3.Foundation
