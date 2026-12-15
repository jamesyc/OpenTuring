module

public import OpenTuring.SetTheory.Graphs.SingletonLifting

/-! Lifting represented canonical singleton graphs. This capability uses
only homogeneous comprehension, pairing and pair uniqueness. -/
@[expose] public section
namespace OpenTuring.Theory.NF
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Membership
open OpenTuring.SetTheory.Cantorian
namespace SingletonGraphs
variable {V : Type u} {E : V → V → Prop}
variable (model : SingletonGraphs E)
include model

theorem strongCantorian_singletons {source : V}
    (strong : IsStronglyCantorian E source) :
    IsStronglyCantorian E (model.singletons source) := by
  letI := model.nonempty
  obtain ⟨old, oldSpec⟩ := strong
  let R : V → V → Prop := fun u v =>
    ∃ x y, At E old x y ∧ Pair E x x u ∧ Pair E y y v
  let types : Fin 4 → Int := Fin.cases (-1) (Fin.cases (-1) (fun _ => 0))
  have first : Definable E types (fun args => At E old (args 1) (args 0)) :=
    Definable.graph_parameter 1 0 rfl old
  have second : Definable E types (fun args => Pair E (args 1) (args 1) (args 2)) :=
    Definable.pair 1 1 2 rfl (by decide)
  have third : Definable E types (fun args => Pair E (args 0) (args 0) (args 3)) :=
    Definable.pair 0 0 3 rfl (by decide)
  obtain ⟨graph, graphSpec⟩ := model.relationGraph_exists
    (R := R) (first.and (second.and third)).ex_first.ex_first
  refine ⟨graph, fun p => (graphSpec p).trans ?_⟩
  constructor
  · rintro ⟨u, v, ⟨x, y, value, singleX, singleY⟩, pair⟩
    obtain ⟨member, oldSingle⟩ := (oldSpec.value model.pair_exists).mp value
    have same : y = u := model.pair_unique oldSingle singleX
    subst y
    exact ⟨u, (model.singletons_spec source u).mpr ⟨x, member, singleX⟩,
      v, singleY, pair⟩
  · rintro ⟨u, member, v, singleton, pair⟩
    obtain ⟨x, hx, singleX⟩ := (model.singletons_spec source u).mp member
    exact ⟨u, v, ⟨x, u, (oldSpec.value model.pair_exists).mpr ⟨hx, singleX⟩,
      singleX, singleton⟩, pair⟩

end SingletonGraphs
end OpenTuring.Theory.NF
