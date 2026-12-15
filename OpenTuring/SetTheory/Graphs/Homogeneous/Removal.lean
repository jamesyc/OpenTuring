module
public import OpenTuring.SetTheory.Graphs.Homogeneous

/-! Removing one target point from an internal injection. A source point
outside the restricted domain supplies a spare image, so the construction
uses only a homogeneous relation graph and no cardinal comparison axiom. -/
@[expose] public section
namespace OpenTuring.Theory.NF
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Membership

namespace HomogeneousGraphs
variable {V : Type u} {E : V → V → Prop} (model : HomogeneousGraphs E)
include model

/-- Restrict an injection to a subdomain and remove one point of its target,
using the image of an excluded source point to repair the possible collision. -/
theorem injects_remove_adjoin {source large target enlarged spare removed graph : V}
    (included : ∀ x, E x source → E x large)
    (spare_mem : E spare large) (spare_not_mem : ¬E spare source)
    (extension : Adjoin E target removed enlarged)
    (injection : Injection E large enlarged graph) : Injects E source target := by
  classical
  letI := model.nonempty
  obtain ⟨replacement, atSpare, _⟩ := injection.functionOn.1 spare spare_mem
  let R : V → V → Prop := fun x y => E x source ∧
    ((At E graph x y ∧ y ≠ removed) ∨ (At E graph x removed ∧ y = replacement))
  have old : Definable E (fun _ : Fin 2 => 0)
      (fun args => At E graph (args 0) (args 1)) := Definable.graph_parameter 0 1 rfl graph
  have atRemoved : Definable E (fun _ : Fin 2 => 0)
      (fun args => At E graph (args 0) removed) := by
    have h : Definable E (fun _ : Fin 3 => 0)
        (fun args => At E graph (args 1) (args 0) ∧ args 0 = removed) :=
      (Definable.graph_parameter 1 0 rfl graph).and (Definable.eq_parameter 0 removed)
    exact h.ex_first.congr (fun args =>
      ⟨fun ⟨v, value, same⟩ => same ▸ value, fun value => ⟨removed, value, rfl⟩⟩)
  have defined : Definable E (fun _ : Fin 2 => 0) (fun args => R (args 0) (args 1)) :=
    (Definable.mem_parameter 0 source).and
      ((old.and (Definable.eq_parameter 1 removed).not).or
        (atRemoved.and (Definable.eq_parameter 1 replacement)))
  obtain ⟨newGraph, spec⟩ := model.relationGraph_exists defined
  have total : ∀ x, E x source → ∃ y, R x y := by
    intro x hx
    obtain ⟨y, value, _⟩ := injection.functionOn.1 x (included x hx)
    by_cases same : y = removed
    · exact ⟨replacement, hx, .inr ⟨same ▸ value, rfl⟩⟩
    · exact ⟨y, hx, .inl ⟨value, same⟩⟩
  have unique : ∀ x y z, R x y → R x z → y = z := by
    rintro x y z ⟨_, first⟩ ⟨_, second⟩
    rcases first with ⟨value, different⟩ | ⟨value, rfl⟩
    · rcases second with ⟨other, _⟩ | ⟨other, _⟩
      · exact injection.value_unique value other
      · exact (different (injection.value_unique value other)).elim
    · rcases second with ⟨other, different⟩ | ⟨_, same⟩
      · exact (different (injection.value_unique other value)).elim
      · exact same.symm
  refine ⟨newGraph, spec.functionOn model.pair_exists total unique (fun _ _ h => h.1), ?_, ?_⟩
  · intro x y value
    obtain ⟨hx, branch⟩ := (spec.value model.pair_exists).mp value
    rcases branch with ⟨oldValue, different⟩ | ⟨oldValue, same⟩
    · exact ((extension y).mp (injection.into x y oldValue)).resolve_right different
    · subst y
      have different : replacement ≠ removed := by
        intro same
        have equalSource : spare = x := injection.unique spare x removed (same ▸ atSpare) oldValue
        exact spare_not_mem (equalSource ▸ hx)
      exact ((extension replacement).mp (injection.into spare replacement atSpare)).resolve_right different
  · intro x z y leftValue rightValue
    obtain ⟨hx, leftBranch⟩ := (spec.value model.pair_exists).mp leftValue
    obtain ⟨hz, rightBranch⟩ := (spec.value model.pair_exists).mp rightValue
    rcases leftBranch with ⟨leftOld, _⟩ | ⟨leftRemoved, same⟩
    · rcases rightBranch with ⟨rightOld, _⟩ | ⟨_, same⟩
      · exact injection.unique x z y leftOld rightOld
      · have equalSource : x = spare := injection.unique x spare replacement (same ▸ leftOld) atSpare
        exact (spare_not_mem (equalSource ▸ hx)).elim
    · subst y
      rcases rightBranch with ⟨rightOld, _⟩ | ⟨rightRemoved, _⟩
      · have equalSource : z = spare := injection.unique z spare replacement rightOld atSpare
        exact (spare_not_mem (equalSource ▸ hz)).elim
      · exact injection.unique x z removed leftRemoved rightRemoved

end HomogeneousGraphs
end OpenTuring.Theory.NF
