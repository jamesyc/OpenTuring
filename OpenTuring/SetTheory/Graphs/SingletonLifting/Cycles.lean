module

public import OpenTuring.SetTheory.Graphs.SingletonLifting
public import OpenTuring.Logic.StratifiedDefinitions.FinitePredicates

/-! A finite cycle of disjoint singleton layers is Cantorian. Under full CS,
each of its layers is strongly Cantorian. All unions, restrictions and
bijection graphs are represented by homogeneous comprehension. The result
uses the shared graph capabilities and applies to both NF and NFU.
-/
@[expose] public section
namespace OpenTuring.Theory.NF
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Membership
open OpenTuring.SetTheory.Cantorian

namespace SingletonGraphs
variable {V : Type u} {E : V → V → Prop}
variable (model : SingletonGraphs E)
include model

/-- Strong Cantorianity passes to any represented subset. -/
theorem strongCantorian_subset {source subset : V}
    (strong : IsStronglyCantorian E source)
    (included : ∀ x, E x subset → E x source) : IsStronglyCantorian E subset := by
  letI := model.nonempty
  obtain ⟨old, oldSpec⟩ := strong
  have defined : Definable E (fun _ : Fin 2 => 0)
      (fun args => E (args 0) subset ∧ At E old (args 0) (args 1)) :=
    (Definable.mem_parameter 0 subset).and (Definable.graph_parameter 0 1 rfl old)
  obtain ⟨graph, spec⟩ := model.relationGraph_exists
    (R := fun x y => E x subset ∧ At E old x y) defined
  refine ⟨graph, fun p => (spec p).trans ?_⟩
  constructor
  · rintro ⟨x, y, ⟨member, value⟩, pair⟩
    exact ⟨x, member, y, ((oldSpec.value model.pair_exists).mp value).2, pair⟩
  · rintro ⟨x, member, y, singleton, pair⟩
    exact ⟨x, y, ⟨member, (oldSpec.value model.pair_exists).mpr
      ⟨included x member, singleton⟩⟩, pair⟩

private theorem layers_defined (layers : Nat → V) (indices : List Nat)
    {n : Nat} {types : Fin n → Int} (x : Fin n) :
    Definable E types (fun args => ∃ i ∈ indices, E (args x) (layers i)) := by
  letI := model.nonempty
  exact Definable.list_any indices (fun i args => E (args x) (layers i))
    (fun i _ => Definable.mem_parameter x (layers i))

/-- A represented finite cycle of disjoint singleton layers has a
represented singleton map on its initial layer. -/
theorem cycle_strongCantorian (cs : OpenTuring.SetTheory.Cantorian.Axiom E)
    (layers : Nat → V) (period : Nat)
    (positive : 0 < period)
    (successor : ∀ i, SingletonImage E (layers i) (layers (i+1)))
    (separated : ∀ i j x, i ≤ period → j ≤ period →
      E x (layers i) → E x (layers j) → i = j)
    (cyclic : Equinumerous E (layers period) (layers 0)) :
    IsStronglyCantorian E (layers 0) := by
  classical
  letI := model.nonempty
  let InCycle : V → Prop := fun x => ∃ i, i < period ∧ E x (layers i)
  let Interior : V → Prop := fun x => ∃ i, 0 < i ∧ i < period ∧ E x (layers i)
  have cycleDefined : Definable E (fun _ : Fin 1 => 0) (fun args => InCycle (args 0)) :=
    (model.layers_defined layers (List.range period) 0).congr (fun _ => by
      simp only [List.mem_range]; rfl)
  obtain ⟨whole, wholeSpec⟩ := model.set_exists (P := InCycle) cycleDefined
  have interiorDefined : Definable E (fun _ : Fin 2 => 0) (fun args => Interior (args 0)) := by
    have defined := model.layers_defined layers ((List.range period).filter (0 < ·))
      (types := fun _ : Fin 2 => 0) 0
    apply defined.congr
    intro args
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨i, ⟨bound, pos⟩, member⟩; exact ⟨i, pos, bound, member⟩
    · rintro ⟨i, pos, bound, member⟩; exact ⟨i, ⟨bound, pos⟩, member⟩
  have wholeImage (x : V) : E x (model.singletons whole) ↔
      ∃ i, 0 < i ∧ i ≤ period ∧ E x (layers i) := by
    constructor
    · intro member
      obtain ⟨y, hy, single⟩ := (model.singletons_spec whole x).mp member
      obtain ⟨i, bound, yi⟩ := (wholeSpec y).mp hy
      exact ⟨i+1, by omega, by omega, (successor i x).mpr ⟨y, yi, single⟩⟩
    · rintro ⟨i, pos, bound, member⟩
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      obtain ⟨y, hy, single⟩ := (successor j x).mp member
      exact (model.singletons_spec whole x).mpr
        ⟨y, (wholeSpec y).mpr ⟨j, by omega, hy⟩, single⟩
  obtain ⟨closing, closingSpec⟩ := cyclic
  let R : V → V → Prop := fun x y => At E closing x y ∨ (Interior x ∧ x = y)
  have defined : Definable E (fun _ : Fin 2 => 0) (fun args => R (args 0) (args 1)) :=
    (Definable.graph_parameter 0 1 rfl closing).or
      (interiorDefined.and (Definable.eq 0 1 rfl))
  obtain ⟨graph, graphSpec⟩ := model.relationGraph_exists defined
  have terminal_not_interior {x : V} (last : E x (layers period)) : ¬Interior x := by
    rintro ⟨i, _, bound, member⟩
    have same := separated period i x (by omega) (by omega) last member
    omega
  have first_not_interior {x : V} (first : E x (layers 0)) : ¬Interior x := by
    rintro ⟨i, pos, bound, member⟩
    have same := separated 0 i x (by omega) (by omega) first member
    omega
  have total : ∀ x, E x (model.singletons whole) → ∃ y, R x y := by
    intro x hx
    obtain ⟨i, pos, bound, member⟩ := (wholeImage x).mp hx
    by_cases last : i = period
    · subst i
      obtain ⟨y, value, _⟩ := closingSpec.functionOn.1 x member
      exact ⟨y, .inl value⟩
    · exact ⟨x, .inr ⟨⟨i, pos, by omega, member⟩, rfl⟩⟩
  have functional : ∀ x y z, R x y → R x z → y = z := by
    intro x y z first second
    rcases first with value | ⟨interior, same⟩
    · rcases second with other | ⟨interior, _⟩
      · exact closingSpec.value_unique value other
      · exact (terminal_not_interior (closingSpec.mem_source value) interior).elim
    · rcases second with value | ⟨_, other⟩
      · exact (terminal_not_interior (closingSpec.mem_source value) interior).elim
      · exact same.symm.trans other
  have bounded : ∀ x y, R x y → E x (model.singletons whole) := by
    intro x y relation
    apply (wholeImage x).mpr
    rcases relation with value | ⟨⟨i, pos, bound, member⟩, _⟩
    · exact ⟨period, positive, Nat.le_refl _, closingSpec.mem_source value⟩
    · exact ⟨i, pos, by omega, member⟩
  have bijective : Bijection E (model.singletons whole) whole graph := by
    refine ⟨⟨graphSpec.functionOn model.pair_exists total functional bounded, ?_, ?_⟩, ?_⟩
    · intro x y value
      apply (wholeSpec y).mpr
      rcases (graphSpec.value model.pair_exists).mp value with old | ⟨⟨i, _, bound, member⟩, rfl⟩
      · exact ⟨0, positive, closingSpec.into x y old⟩
      · exact ⟨i, bound, member⟩
    · intro x y z first second
      rcases (graphSpec.value model.pair_exists).mp first with old | ⟨interior, same⟩
      · rcases (graphSpec.value model.pair_exists).mp second with other | ⟨otherInterior, otherSame⟩
        · exact closingSpec.unique x y z old other
        · exact (first_not_interior (closingSpec.into x z old) (otherSame ▸ otherInterior)).elim
      · rcases (graphSpec.value model.pair_exists).mp second with old | ⟨_, other⟩
        · exact (first_not_interior (closingSpec.into y z old) (same ▸ interior)).elim
        · exact same.trans other.symm
    · intro y member
      obtain ⟨i, bound, yi⟩ := (wholeSpec y).mp member
      by_cases first : i = 0
      · subst i
        obtain ⟨x, last, value⟩ := closingSpec.onto y yi
        exact ⟨x, (wholeImage x).mpr ⟨period, positive, Nat.le_refl _, last⟩,
          (graphSpec.value model.pair_exists).mpr (.inl value)⟩
      · exact ⟨y, (wholeImage y).mpr ⟨i, by omega, by omega, yi⟩,
          (graphSpec.value model.pair_exists).mpr (.inr ⟨⟨i, by omega, bound, yi⟩, rfl⟩)⟩
  obtain ⟨inverse, reversal, _⟩ := model.inverseBijection_exists bijective
  have cantorian : IsCantorian E whole := isCantorian_of_reverseBijection model.pair_exists
    (model.singletons_spec whole) bijective reversal
  exact model.strongCantorian_subset (cs whole cantorian)
    (fun x hx => (wholeSpec x).mpr ⟨0, positive, hx⟩)

end SingletonGraphs
end OpenTuring.Theory.NF
