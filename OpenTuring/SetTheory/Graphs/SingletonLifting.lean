module
public import OpenTuring.SetTheory.Graphs.Homogeneous
public import OpenTuring.SetTheory.Cantorian.Basic

/-! Singleton cardinal operations from represented graphs, singleton images,
and homogeneous comprehension, without unrestricted extensionality. -/
@[expose] public section

namespace OpenTuring.Theory.NF
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Membership
open OpenTuring.SetTheory.Cantorian
open OpenTuring.Logic.FirstOrder.Internal

variable {V : Type u} {E : V → V → Prop}

private theorem singleton_injective {x y p : V} (first : Pair E x x p) (second : Pair E y y p) :
    x = y := ((second x).mp ((first x).mpr (.inl rfl))).elim id id

private def LiftSingleton (E : V → V → Prop) (graph u v : V) : Prop :=
  ∃ x y, At E graph x y ∧ Pair E x x u ∧ Pair E y y v

private def StripSingleton (E : V → V → Prop) (graph x y : V) : Prop :=
  ∃ u v, Pair E x x u ∧ Pair E y y v ∧ At E graph u v

private theorem liftSingleton_definable [Nonempty V] (graph : V) :
    Definable E (fun _ : Fin 2 => 0) (fun args => LiftSingleton E graph (args 0) (args 1)) := by
  let types : Fin 4 → Int := Fin.cases (-1) (Fin.cases (-1) (fun _ => 0))
  have value : Definable E types (fun args => At E graph (args 1) (args 0)) :=
    Definable.graph_parameter 1 0 rfl graph
  have first : Definable E types (fun args => Pair E (args 1) (args 1) (args 2)) :=
    Definable.pair 1 1 2 rfl (by decide)
  have second : Definable E types (fun args => Pair E (args 0) (args 0) (args 3)) :=
    Definable.pair 0 0 3 rfl (by decide)
  exact (value.and (first.and second)).ex_first.ex_first

private theorem stripSingleton_definable [Nonempty V] (graph : V) :
    Definable E (fun _ : Fin 2 => 0) (fun args => StripSingleton E graph (args 0) (args 1)) := by
  let types : Fin 4 → Int := Fin.cases 1 (Fin.cases 1 (fun _ => 0))
  have first : Definable E types (fun args => Pair E (args 2) (args 2) (args 1)) :=
    Definable.pair 2 2 1 rfl rfl
  have second : Definable E types (fun args => Pair E (args 3) (args 3) (args 0)) :=
    Definable.pair 3 3 0 rfl rfl
  have value : Definable E types (fun args => At E graph (args 1) (args 0)) :=
    Definable.graph_parameter 1 0 rfl graph
  exact (first.and (second.and value)).ex_first.ex_first

/-- The precise capabilities used by singleton lifting and cancellation.
Both strong and weak extensional theories supply these by comprehension. -/
structure SingletonGraphs (E : V → V → Prop) extends HomogeneousGraphs E where
  singletons : V → V
  singletons_spec : ∀ a, SingletonImage E a (singletons a)
  pair_unique : ∀ {a b p q}, Pair E a b p → Pair E a b q → p = q
  set_exists : ∀ {P : V → Prop},
    Definable E (fun _ : Fin 1 => 0) (fun args => P (args 0)) →
    ∃ a, ∀ x, E x a ↔ P x

namespace SingletonGraphs
variable (model : SingletonGraphs E)
include model

private theorem liftSingleton_injection {a b graph lifted : V}
    (injection : Injection E a b graph) (spec : RelationGraph E (LiftSingleton E graph) lifted) :
    Injection E (model.singletons a) (model.singletons b) lifted := by
  have total : ∀ u, E u (model.singletons a) → ∃ v, LiftSingleton E graph u v := by
    intro u hu
    obtain ⟨x, hx, singleX⟩ := (model.singletons_spec a u).mp hu
    obtain ⟨y, value, _⟩ := injection.functionOn.1 x hx
    obtain ⟨v, singleY⟩ := model.pair_exists y y
    exact ⟨v, x, y, value, singleX, singleY⟩
  have unique : ∀ u v w, LiftSingleton E graph u v → LiftSingleton E graph u w → v = w := by
    rintro u v w ⟨x, y, value, singleX, singleY⟩ ⟨x', y', value', singleX', singleY'⟩
    have same := singleton_injective singleX singleX'
    subst x'
    have same := injection.value_unique value value'
    subst y'
    exact model.pair_unique singleY singleY'
  have bounded : ∀ u v, LiftSingleton E graph u v → E u (model.singletons a) := by
    rintro u v ⟨x, y, value, singleX, _⟩
    exact (model.singletons_spec a u).mpr ⟨x, injection.mem_source value, singleX⟩
  refine ⟨spec.functionOn model.pair_exists total unique bounded, ?_, ?_⟩
  · intro u v value
    obtain ⟨x, y, old, _, singleY⟩ := (spec.value model.pair_exists).mp value
    exact (model.singletons_spec b v).mpr ⟨y, injection.into x y old, singleY⟩
  · intro u w v first second
    obtain ⟨x, y, old, singleX, singleY⟩ := (spec.value model.pair_exists).mp first
    obtain ⟨x', y', old', singleX', singleY'⟩ := (spec.value model.pair_exists).mp second
    have same := singleton_injective singleY singleY'
    subst y'
    have same := injection.unique x x' y old old'
    subst x'
    exact model.pair_unique singleX singleX'

private theorem stripSingleton_injection {a b graph stripped : V}
    (injection : Injection E (model.singletons a) (model.singletons b) graph)
    (spec : RelationGraph E (StripSingleton E graph) stripped) : Injection E a b stripped := by
  have total : ∀ x, E x a → ∃ y, StripSingleton E graph x y := by
    intro x hx
    obtain ⟨u, singleX⟩ := model.pair_exists x x
    have hu := (model.singletons_spec a u).mpr ⟨x, hx, singleX⟩
    obtain ⟨v, value, _⟩ := injection.functionOn.1 u hu
    obtain ⟨y, _, singleY⟩ := (model.singletons_spec b v).mp (injection.into _ _ value)
    exact ⟨y, u, v, singleX, singleY, value⟩
  have unique : ∀ x y z, StripSingleton E graph x y → StripSingleton E graph x z → y = z := by
    rintro x y z ⟨u, v, singleX, singleY, value⟩ ⟨u', v', singleX', singleZ, value'⟩
    have same := model.pair_unique singleX singleX'
    subst u'
    have same := injection.value_unique value value'
    subst v'
    exact singleton_injective singleY singleZ
  have bounded : ∀ x y, StripSingleton E graph x y → E x a := by
    rintro x y ⟨u, v, singleX, _, value⟩
    exact ((model.singletons_spec a).element singleX).mp (injection.mem_source value)
  refine ⟨spec.functionOn model.pair_exists total unique bounded, ?_, ?_⟩
  · intro x y value
    obtain ⟨u, v, _, singleY, old⟩ := (spec.value model.pair_exists).mp value
    exact ((model.singletons_spec b).element singleY).mp (injection.into u v old)
  · intro x z y first second
    obtain ⟨u, v, singleX, singleY, old⟩ := (spec.value model.pair_exists).mp first
    obtain ⟨u', v', singleZ, singleY', old'⟩ := (spec.value model.pair_exists).mp second
    have same := model.pair_unique singleY singleY'
    subst v'
    have same := injection.unique u u' v old old'
    subst u'
    exact singleton_injective singleX singleZ

theorem singletons_injects {a b : V} (h : Injects E a b) :
    Injects E (model.singletons a) (model.singletons b) := by
  letI := model.nonempty
  obtain ⟨graph, injection⟩ := h
  obtain ⟨lifted, spec⟩ := model.relationGraph_exists (liftSingleton_definable graph)
  exact ⟨lifted, model.liftSingleton_injection injection spec⟩

theorem singletons_reflect_injects {a b : V}
    (h : Injects E (model.singletons a) (model.singletons b)) : Injects E a b := by
  letI := model.nonempty
  obtain ⟨graph, injection⟩ := h
  obtain ⟨stripped, spec⟩ := model.relationGraph_exists (stripSingleton_definable graph)
  exact ⟨stripped, model.stripSingleton_injection injection spec⟩

theorem singletons_equinumerous {a b : V} (h : Equinumerous E a b) :
    Equinumerous E (model.singletons a) (model.singletons b) := by
  letI := model.nonempty
  obtain ⟨graph, bijection⟩ := h
  obtain ⟨lifted, spec⟩ := model.relationGraph_exists (liftSingleton_definable graph)
  refine ⟨lifted, ⟨model.liftSingleton_injection bijection.toInjection spec, ?_⟩⟩
  intro v hv
  obtain ⟨y, hy, singleY⟩ := (model.singletons_spec b v).mp hv
  obtain ⟨x, hx, value⟩ := bijection.onto y hy
  obtain ⟨u, singleX⟩ := model.pair_exists x x
  exact ⟨u, (model.singletons_spec a u).mpr ⟨x, hx, singleX⟩,
    (spec.value model.pair_exists).mpr ⟨x, y, value, singleX, singleY⟩⟩

theorem singletons_reflect_equinumerous {a b : V}
    (h : Equinumerous E (model.singletons a) (model.singletons b)) : Equinumerous E a b := by
  letI := model.nonempty
  obtain ⟨graph, bijection⟩ := h
  obtain ⟨stripped, spec⟩ := model.relationGraph_exists (stripSingleton_definable graph)
  refine ⟨stripped, ⟨model.stripSingleton_injection bijection.toInjection spec, ?_⟩⟩
  intro y hy
  obtain ⟨v, singleY⟩ := model.pair_exists y y
  have hv := (model.singletons_spec b v).mpr ⟨y, hy, singleY⟩
  obtain ⟨u, hu, value⟩ := bijection.onto v hv
  obtain ⟨x, hx, singleX⟩ := (model.singletons_spec a u).mp hu
  exact ⟨x, hx, (spec.value model.pair_exists).mpr ⟨u, v, singleX, singleY, value⟩⟩

/-- Every set injecting into the universal singleton image is equipollent to
the singleton image of its actual stripped range. -/
theorem singletons_preimage {a universalSet : V}
    (h : Injects E a (model.singletons universalSet)) :
    ∃ b, Equinumerous E a (model.singletons b) := by
  letI := model.nonempty
  obtain ⟨graph, injection⟩ := h
  let types : Fin 3 → Int := Fin.cases 1 (Fin.cases 1 (fun _ => 0))
  have single : Definable E types (fun args => Pair E (args 2) (args 2) (args 1)) :=
    Definable.pair 2 2 1 rfl rfl
  have value : Definable E types (fun args => At E graph (args 0) (args 1)) :=
    Definable.graph_parameter 0 1 rfl graph
  have defined : Definable E (fun _ : Fin 1 => 0)
      (fun args => ∃ singleton x, Pair E (args 0) (args 0) singleton ∧ At E graph x singleton) :=
    (single.and value).ex_first.ex_first
  obtain ⟨b, rangeSpec⟩ := model.set_exists (P := fun y =>
    ∃ singleton x, Pair E y y singleton ∧ At E graph x singleton) defined
  have range (u : V) : E u (model.singletons b) ↔ ∃ x, At E graph x u := by
    constructor
    · intro member
      obtain ⟨y, hy, singleY⟩ := (model.singletons_spec b u).mp member
      obtain ⟨v, x, otherSingle, value⟩ := (rangeSpec y).mp hy
      have same := model.pair_unique otherSingle singleY
      exact ⟨x, same ▸ value⟩
    · rintro ⟨x, value⟩
      obtain ⟨y, _, singleY⟩ := (model.singletons_spec universalSet u).mp (injection.into x u value)
      exact (model.singletons_spec b u).mpr ⟨y, (rangeSpec y).mpr ⟨u, x, singleY, value⟩, singleY⟩
  refine ⟨b, graph, ⟨⟨injection.functionOn, ?_, injection.unique⟩, ?_⟩⟩
  · intro x y value
    exact (range y).mpr ⟨x, value⟩
  · intro y hy
    obtain ⟨x, value⟩ := (range y).mp hy
    exact ⟨x, injection.mem_source value, value⟩

end SingletonGraphs
end OpenTuring.Theory.NF
