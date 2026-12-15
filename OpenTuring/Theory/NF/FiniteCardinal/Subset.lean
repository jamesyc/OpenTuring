module
public import OpenTuring.Theory.NF.FiniteCardinal

/-! Subsets of internally finite sets and the predecessor alternative. Both
are proved before any Infinity principle is assumed. -/
@[expose] public section

namespace OpenTuring.Theory.NF
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Membership
open OpenTuring.SetTheory.FiniteCardinal

variable {V : Type u} {E : V → V → Prop}

namespace SetModel
variable (model : SetModel E)
include model

theorem finite_subset {empty zero domain a b : V}
    (emptySpec : Empty E empty) (zeroSpec : Pair E empty empty zero)
    (natural : NaturalClasses E zero domain)
    (finite : Finite E domain a) (subset : Subset E b a) : Finite E domain b := by
  classical
  letI := model.nonempty
  have subsets : Definable E (fun _ : Fin 2 => 0)
      (fun args => Subset E (args 0) (args 1)) := Definable.subset 0 1 rfl
  have finiteness : Definable E (fun _ : Fin 2 => 0)
      (fun args => Finite E domain (args 0)) := Definable.finite domain 0
  have predicate : Definable E (fun _ : Fin 1 => 0)
      (fun args => ∀ b, Subset E b (args 0) → Finite E domain b) :=
    (subsets.imp finiteness).all_first
  have emptyFinite : Finite E domain empty :=
    ⟨zero, natural.zero_mem, (zeroSpec empty).mpr (.inl rfl)⟩
  have base : ∀ b, Subset E b empty → Finite E domain b := by
    intro b hb
    have same : b = empty := model.extensional b empty
      (fun x => ⟨fun hx => (emptySpec x (hb x hx)).elim, fun hx => (emptySpec x hx).elim⟩)
    exact same.symm ▸ emptyFinite
  have step : ∀ a x result,
      (∀ b, Subset E b a → Finite E domain b) → Adjoin E a x result →
      ∀ b, Subset E b result → Finite E domain b := by
    intro a x result ih extension b subset
    obtain ⟨removed, removeSpec⟩ := model.remove_exists b x
    have included : Subset E removed a := by
      intro y hy
      obtain ⟨member, ne⟩ := (removeSpec y).mp hy
      exact ((extension y).mp (subset y member)).elim id (fun same => (ne same).elim)
    have oldFinite := ih removed included
    by_cases hx : E x b
    · have restore : Adjoin E removed x b := by
        intro y
        constructor
        · intro hy
          by_cases same : y = x
          · exact .inr same
          · exact .inl ((removeSpec y).mpr ⟨hy, same⟩)
        · intro hy
          exact hy.elim (fun h => ((removeSpec y).mp h).1) (fun same => same ▸ hx)
      exact model.finite_adjoin natural oldFinite restore
    · have same : removed = b := model.extensional removed b (fun y =>
        ⟨fun h => ((removeSpec y).mp h).1,
          fun h => (removeSpec y).mpr ⟨h, fun same => hx (same ▸ h)⟩⟩)
      exact same ▸ oldFinite
  exact model.finiteSet_induction_definable zeroSpec natural predicate base step a finite b subset

/-- If the universal set is internally finite, every set is internally finite. -/
theorem finite_all_of_universal {empty zero domain universalSet : V}
    (emptySpec : Empty E empty) (zeroSpec : Pair E empty empty zero)
    (natural : NaturalClasses E zero domain) (universal : ∀ x, E x universalSet)
    (finite : Finite E domain universalSet) : ∀ a, Finite E domain a :=
  fun _a => model.finite_subset emptySpec zeroSpec natural finite (fun x _ => universal x)

theorem natural_predecessor {zero domain n : V} (natural : NaturalClasses E zero domain)
    (member : E n domain) : n = zero ∨ ∃ k, E k domain ∧ Successor E k n := by
  letI := model.nonempty
  have old : Definable E (fun _ : Fin 2 => 0)
      (fun args => E (args 0) domain) := Definable.mem_parameter 0 domain
  have successor : Definable E (fun _ : Fin 2 => 0)
      (fun args => Successor E (args 0) (args 1)) := Definable.classSuccessor 0 1 rfl
  have pred : Definable E (fun _ : Fin 1 => 0)
      (fun args => ∃ k, E k domain ∧ Successor E k (args 0)) := (old.and successor).ex_first
  have zeroCase : Definable E (fun _ : Fin 1 => 0)
      (fun args => args 0 = zero) := Definable.eq_parameter 0 zero
  exact model.natural_induction natural
    (P := fun n => n = zero ∨ ∃ k, E k domain ∧ Successor E k n) (zeroCase.or pred) (.inl rfl)
    (fun k next hk _ successor => .inr ⟨k, hk, successor⟩) n member

end SetModel
end OpenTuring.Theory.NF
