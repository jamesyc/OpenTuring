module

public import OpenTuring.Theory.NFU.Closure

/-! The ordinary internal-set induction rule for least generated
collections, applied to stratified predicates in weak-extensional models. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.SetModel
open OpenTuring.SetTheory.Membership
open NF (Definable)
variable {V : Type u} {S : V → Prop} {E R : V → V → Prop}
variable (model : SetModel S E)
include model

theorem generated_induction {seed closure : V} (generated : Generated E R seed closure)
    {P : V → Prop} {t : Int}
    (defined : Definable E (fun _ : Fin 1 => t) (fun args => P (args 0)))
    (base : ∀ x, E x seed → P x)
    (step : ∀ x y, E x closure → P x → R x y → P y) :
    ∀ x, E x closure → P x := by
  obtain ⟨family, _, familySpec⟩ := model.set_exists defined
  have intersections : ∀ a b, ∃ c, ∀ x, E x c ↔ E x a ∧ E x b := by
    intro a b
    obtain ⟨c, _, spec⟩ := model.set_exists (P := fun x => E x a ∧ E x b) (t := 0)
      ((Definable.mem_parameter 0 a).and (Definable.mem_parameter 0 b))
    exact ⟨c, spec⟩
  have induction := generated.induction intersections
    (fun x hx => (familySpec x).mpr (base x hx))
    (fun x y hx property edge => (familySpec y).mpr (step x y hx ((familySpec x).mp property) edge))
  exact fun x hx => (familySpec x).mp (induction x hx)

end OpenTuring.Theory.NFU.SetModel
