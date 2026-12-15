module
public import OpenTuring.SetTheory.Graphs.Homogeneous
public import OpenTuring.SetTheory.Membership.Small

/-! Stratified small-cardinality predicates and the represented two-point
injection. No strong extensionality hypothesis is used. -/
@[expose] public section
namespace OpenTuring.Theory.NF
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Membership
variable {V : Type u} {E : V → V → Prop}

namespace Definable
theorem two {n : Nat} {types : Fin n → Int} [Nonempty V] (a : Fin n) :
    Definable E types (fun args => Two E (args a)) := by
  let t := types a - 1
  let inner : Fin (n+2) → Int := Fin.cases t (Fin.cases t types)
  have different : Definable E inner (fun args => args (0 : Fin (n+1)).succ ≠ args 0) :=
    (eq (0 : Fin (n+1)).succ 0 rfl).not
  have pair : Definable E inner
      (fun args => Pair E (args (0 : Fin (n+1)).succ) (args 0) (args a.succ.succ)) :=
    pair (0 : Fin (n+1)).succ 0 a.succ.succ rfl (by change types a = types a - 1 + 1; omega)
  exact (different.and pair).ex_first.ex_first

theorem atLeastTwo {n : Nat} {types : Fin n → Int} [Nonempty V] (a : Fin n) :
    Definable E types (fun args => AtLeastTwo E (args a)) := by
  let t := types a - 1
  let inner : Fin (n+2) → Int := Fin.cases t (Fin.cases t types)
  have first : Definable E inner (fun args => E (args (0 : Fin (n+1)).succ) (args a.succ.succ)) :=
    mem (0 : Fin (n+1)).succ a.succ.succ (by change types a - 1 + 1 = types a; omega)
  have second : Definable E inner (fun args => E (args 0) (args a.succ.succ)) :=
    mem 0 a.succ.succ (by change types a - 1 + 1 = types a; omega)
  have different : Definable E inner (fun args => args (0 : Fin (n+1)).succ ≠ args 0) :=
    (eq (0 : Fin (n+1)).succ 0 rfl).not
  exact (first.and (second.and different)).ex_first.ex_first
end Definable

theorem HomogeneousGraphs.two_injects_atLeastTwo (graphs : HomogeneousGraphs E)
    {a b : V} (source : Two E a) (target : AtLeastTwo E b) : Injects E a b := by
  letI := graphs.nonempty
  obtain ⟨x, y, different, sourceSpec⟩ := source
  obtain ⟨u, v, hu, hv, distinct⟩ := target
  let R : V → V → Prop := fun p q => (p = x ∧ q = u) ∨ (p = y ∧ q = v)
  have defined : Definable E (fun _ : Fin 2 => 0) (fun args => R (args 0) (args 1)) :=
    ((Definable.eq_parameter 0 x).and (Definable.eq_parameter 1 u)).or
      ((Definable.eq_parameter 0 y).and (Definable.eq_parameter 1 v))
  obtain ⟨graph, spec⟩ := graphs.relationGraph_exists defined
  have total : ∀ p, E p a → ∃ q, R p q := by
    intro p hp
    rcases (sourceSpec p).mp hp with rfl | rfl
    · exact ⟨u, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨v, .inr ⟨rfl, rfl⟩⟩
  have unique : ∀ p q r, R p q → R p r → q = r := by
    intro p q r h k
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases k with ⟨same, rfl⟩ | ⟨same, rfl⟩
    · rfl
    · exact (different same).elim
    · exact (different same.symm).elim
    · rfl
  refine ⟨graph, spec.functionOn graphs.pair_exists total unique ?_, ?_, ?_⟩
  · intro p q relation
    exact (sourceSpec p).mpr (relation.elim (fun h => .inl h.1) (fun h => .inr h.1))
  · intro p q value
    rcases (spec.value graphs.pair_exists).mp value with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact hu
    · exact hv
  · intro p q r first second
    rcases (spec.value graphs.pair_exists).mp first with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases (spec.value graphs.pair_exists).mp second with ⟨rfl, same⟩ | ⟨rfl, same⟩
    · rfl
    · exact (distinct same).elim
    · exact (distinct same.symm).elim
    · rfl

end OpenTuring.Theory.NF
