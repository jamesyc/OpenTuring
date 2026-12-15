module
public import OpenTuring.Theory.NFU.CardinalOperations
public import OpenTuring.SetTheory.Membership.Infinity

/-! Denying the precise adjunction-family Infinity statement implies
stratified finite-set induction on every object. Memberless urelements are
handled by the base case, not identified with the Boolean empty set. -/
@[expose] public section
namespace OpenTuring.Theory.NFU
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Membership
open NF (Definable)

namespace SetModel
variable {V : Type u} {S : V → Prop} {E : V → V → Prop} [Nonempty V]
variable (model : SetModel S E)
include model

theorem finite_induction_of_not_infinity (denied : ¬AdjunctionInfinity E)
    {P : V → Prop}
    (defined : Definable E (fun _ : Fin 1 => 0) (fun args => P (args 0)))
    (base : ∀ a, Empty E a → P a)
    (step : ∀ a x result, P a → Adjoin E a x result → P result) : ∀ a, P a := by
  classical
  have property : Definable E (fun _ : Fin 2 => 0) (fun args => P (args 0)) := by
    have h := defined.rename (fun _ : Fin 2 => 0) (fun _ => 0) (by decide)
    exact h.congr (fun _ => Iff.rfl)
  have subset : Definable E (fun _ : Fin 2 => 0)
      (fun args => Subset E (args 0) (args 1)) := Definable.subset 0 1 rfl
  have predicate : Definable E (fun _ : Fin 1 => 0)
      (fun args => ∀ u, Subset E u (args 0) → P u) := (subset.imp property).all_first
  obtain ⟨family, _, spec⟩ := model.set_exists
    (P := fun a => ∀ u, Subset E u a → P u) predicate
  have emptyMember : ∀ a, Empty E a → E a family := by
    intro a empty
    apply (spec a).mpr
    intro u included
    exact base u (fun x member => empty x (included x member))
  have closed : ∀ a x result, E a family → Adjoin E a x result → E result family := by
    intro a x result member extension
    apply (spec result).mpr
    intro u included
    have removeDefined : Definable E (fun _ : Fin 1 => 0)
        (fun args => E (args 0) u ∧ args 0 ≠ x) :=
      (Definable.mem_parameter 0 u).and (Definable.eq_parameter 0 x).not
    obtain ⟨removed, setRemoved, removedSpec⟩ := model.set_exists
      (P := fun z => E z u ∧ z ≠ x) removeDefined
    have oldSubset : Subset E removed a := by
      intro z hz
      obtain ⟨inU, different⟩ := (removedSpec z).mp hz
      rcases (extension z).mp (included z inU) with old | same
      · exact old
      · exact (different same).elim
    have previous : P removed := (spec a).mp member removed oldSubset
    by_cases added : E x u
    · apply step removed x u previous
      intro z
      constructor
      · intro hz
        by_cases same : z = x
        · exact .inr same
        · exact .inl ((removedSpec z).mpr ⟨hz, same⟩)
      · rintro (old | rfl)
        · exact ((removedSpec z).mp old).1
        · exact added
    · by_cases setU : S u
      · have same : removed = u := model.extensional setRemoved setU (fun z =>
          (removedSpec z).trans ⟨fun h => h.1,
            fun h => ⟨h, fun eq => added (eq ▸ h)⟩⟩)
        exact same ▸ previous
      · exact base u (fun z hz => setU (model.member_set hz))
  intro a
  apply Classical.byContradiction
  intro failure
  apply denied
  refine ⟨family, emptyMember, closed, ?_⟩
  intro universalSet universal member
  exact failure ((spec universalSet).mp member a (fun x _ => universal x))

end SetModel
end OpenTuring.Theory.NFU
