module
public import OpenTuring.SetTheory.Graphs.SingletonLifting
public import OpenTuring.SetTheory.Membership.StratifiedFormulas.Cardinals
public import OpenTuring.SetTheory.Membership.StratifiedFormulas.RelationImage

/-! Powerset covariance and singleton/powerset exchange with explicitly
guarded extensionality. The same graph constructions serve NF and NFU. -/
@[expose] public section
namespace OpenTuring.Theory.NF
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Membership
open OpenTuring.SetTheory.Cantorian

variable {V : Type u} {S : V → Prop} {E : V → V → Prop}

structure PowerGraphs (S : V → Prop) (E : V → V → Prop) extends SingletonGraphs E where
  extensional : ∀ {a b}, S a → S b → (∀ x, E x a ↔ E x b) → a = b
  set_defined : ∀ {n : Nat} (types : Fin n → Int) (a : Fin n),
    Definable E types (fun args => S (args a))
  singletons_set : ∀ a, S (singletons a)
  powerset : V → V
  powerset_spec : ∀ a x, E x (powerset a) ↔ S x ∧ Subset E x a
  set_exists_with_set : ∀ {P : V → Prop},
    Definable E (fun _ : Fin 1 => 0) (fun args => P (args 0)) →
    ∃ a, S a ∧ ∀ x, E x a ↔ P x
  relationImage_exists : ∀ {R : V → V → Prop},
    Definable E (fun _ : Fin 2 => 0) (fun args => R (args 0) (args 1)) →
    ∀ a, ∃ image, S image ∧ RelationImage E R a image
  union_exists : ∀ a, ∃ result, S result ∧ ∀ x, E x result ↔ ∃ y, E y a ∧ E x y

private def PowerImage (S : V → Prop) (E : V → V → Prop) (source graph a b : V) : Prop :=
  S a ∧ Subset E a source ∧ S b ∧ RelationImage E (At E graph) a b

private def PowerExchange (S : V → Prop) (E : V → V → Prop) (source u image : V) : Prop :=
  ∃ a, Pair E a a u ∧ S a ∧ Subset E a source ∧ S image ∧ SingletonImage E a image

namespace PowerGraphs
variable (model : PowerGraphs S E)
include model

private theorem powerImage_definable (source graph : V) :
    Definable E (fun _ : Fin 2 => 0) (fun args => PowerImage S E source graph (args 0) (args 1)) := by
  letI := model.nonempty
  have relation : Definable E (fun _ : Fin 2 => 0) (fun args => At E graph (args 0) (args 1)) :=
    Definable.graph_parameter 0 1 rfl graph
  exact (model.set_defined _ 0).and ((Definable.subset_to_parameter 0 source).and
    ((model.set_defined _ 1).and (relation.relationImage 0 1 rfl)))

private theorem powerExchange_definable (source : V) :
    Definable E (fun _ : Fin 2 => 0) (fun args => PowerExchange S E source (args 0) (args 1)) := by
  letI := model.nonempty
  let types : Fin 3 → Int := Fin.cases (-1) (fun _ => 0)
  have single : Definable E types (fun args => Pair E (args 0) (args 0) (args 1)) :=
    Definable.pair 0 0 1 rfl (by decide)
  have subset : Definable E types (fun args => Subset E (args 0) source) :=
    Definable.subset_to_parameter 0 source
  have image : Definable E types (fun args => SingletonImage E (args 0) (args 2)) :=
    Definable.singletonImage 0 2 (by decide)
  exact (single.and ((model.set_defined _ 0).and
    (subset.and ((model.set_defined _ 2).and image)))).ex_first

private theorem powerImage_injection {a b graph lifted : V}
    (injection : Injection E a b graph)
    (spec : RelationGraph E (PowerImage S E a graph) lifted) :
    Injection E (model.powerset a) (model.powerset b) lifted := by
  letI := model.nonempty
  have relation : Definable E (fun _ : Fin 2 => 0) (fun args => At E graph (args 0) (args 1)) :=
    Definable.graph_parameter 0 1 rfl graph
  have total : ∀ x, E x (model.powerset a) → ∃ y, PowerImage S E a graph x y := by
    intro x hx
    obtain ⟨y, setY, imageSpec⟩ := model.relationImage_exists relation x
    obtain ⟨setX, subset⟩ := (model.powerset_spec a x).mp hx
    exact ⟨y, setX, subset, setY, imageSpec⟩
  have unique : ∀ x y z, PowerImage S E a graph x y → PowerImage S E a graph x z → y = z := by
    intro x y z first second
    exact model.extensional first.2.2.1 second.2.2.1
      (fun v => (first.2.2.2 v).trans (second.2.2.2 v).symm)
  have bounded : ∀ x y, PowerImage S E a graph x y → E x (model.powerset a) :=
    fun x _ h => (model.powerset_spec a x).mpr ⟨h.1, h.2.1⟩
  refine ⟨spec.functionOn model.pair_exists total unique bounded, ?_, ?_⟩
  · intro x y value
    obtain ⟨_, _, setY, imageSpec⟩ := (spec.value model.pair_exists).mp value
    apply (model.powerset_spec b y).mpr
    refine ⟨setY, ?_⟩
    intro v hv
    obtain ⟨u, _, old⟩ := (imageSpec v).mp hv
    exact injection.into u v old
  · intro x z y first second
    obtain ⟨setX, xSubset, _, xImage⟩ := (spec.value model.pair_exists).mp first
    obtain ⟨setZ, zSubset, _, zImage⟩ := (spec.value model.pair_exists).mp second
    have included {x z y : V} (xSubset : Subset E x a)
        (xImage : RelationImage E (At E graph) x y) (zImage : RelationImage E (At E graph) z y) :
        Subset E x z := by
      intro u hu
      obtain ⟨v, value, _⟩ := injection.functionOn.1 u (xSubset u hu)
      obtain ⟨w, hw, other⟩ := (zImage v).mp ((xImage v).mpr ⟨u, hu, value⟩)
      exact (injection.unique u w v value other).symm ▸ hw
    exact model.extensional setX setZ
      (fun u => ⟨included xSubset xImage zImage u, included zSubset zImage xImage u⟩)

theorem powerset_injects {a b : V} (h : Injects E a b) :
    Injects E (model.powerset a) (model.powerset b) := by
  obtain ⟨graph, injection⟩ := h
  obtain ⟨lifted, spec⟩ := model.relationGraph_exists (model.powerImage_definable a graph)
  exact ⟨lifted, model.powerImage_injection injection spec⟩

theorem powerset_equinumerous {a b : V} (h : Equinumerous E a b) :
    Equinumerous E (model.powerset a) (model.powerset b) := by
  letI := model.nonempty
  obtain ⟨graph, bijection⟩ := h
  obtain ⟨lifted, spec⟩ := model.relationGraph_exists (model.powerImage_definable a graph)
  refine ⟨lifted, ⟨model.powerImage_injection bijection.toInjection spec, ?_⟩⟩
  intro y hy
  obtain ⟨setY, ySubset⟩ := (model.powerset_spec b y).mp hy
  have inTarget : Definable E (fun _ : Fin 2 => 0) (fun args => E (args 0) y) :=
    Definable.mem_parameter 0 y
  have value : Definable E (fun _ : Fin 2 => 0) (fun args => At E graph (args 1) (args 0)) :=
    Definable.graph_parameter 1 0 rfl graph
  have someValue := (inTarget.and value).ex_first
  have inSource : Definable E (fun _ : Fin 1 => 0) (fun args => E (args 0) a) :=
    Definable.mem_parameter 0 a
  have predicate : Definable E (fun _ : Fin 1 => 0)
      (fun args => E (args 0) a ∧ ∃ v, E v y ∧ At E graph (args 0) v) := inSource.and someValue
  obtain ⟨x, setX, xSpec⟩ := model.set_exists_with_set (P := fun u => E u a ∧ ∃ v, E v y ∧ At E graph u v) predicate
  have xSubset : Subset E x a := fun u hu => ((xSpec u).mp hu).1
  have imageSpec : RelationImage E (At E graph) x y := by
    intro v
    constructor
    · intro hv
      obtain ⟨u, hu, old⟩ := bijection.onto v (ySubset v hv)
      exact ⟨u, (xSpec u).mpr ⟨hu, v, hv, old⟩, old⟩
    · rintro ⟨u, hu, old⟩
      obtain ⟨_, w, hw, other⟩ := (xSpec u).mp hu
      exact (bijection.toInjection.value_unique old other).symm ▸ hw
  exact ⟨x, (model.powerset_spec a x).mpr ⟨setX, xSubset⟩,
    (spec.value model.pair_exists).mpr ⟨setX, xSubset, setY, imageSpec⟩⟩

theorem singletons_powerset_exchange (a : V) :
    Equinumerous E (model.singletons (model.powerset a)) (model.powerset (model.singletons a)) := by
  obtain ⟨graph, spec⟩ := model.relationGraph_exists (model.powerExchange_definable a)
  have total : ∀ u, E u (model.singletons (model.powerset a)) → ∃ image, PowerExchange S E a u image := by
    intro u hu
    obtain ⟨x, hx, single⟩ := (model.singletons_spec (model.powerset a) u).mp hu
    obtain ⟨setX, subset⟩ := (model.powerset_spec a x).mp hx
    exact ⟨model.singletons x, x, single, setX, subset, model.singletons_set x, model.singletons_spec x⟩
  have unique : ∀ u image other, PowerExchange S E a u image → PowerExchange S E a u other → image = other := by
    rintro u image other ⟨x, single, _, _, setImage, imageSpec⟩
      ⟨y, otherSingle, _, _, setOther, otherSpec⟩
    have same : x = y := ((otherSingle x).mp ((single x).mpr (.inl rfl))).elim id id
    subst y
    exact model.extensional setImage setOther (fun z => (imageSpec z).trans (otherSpec z).symm)
  have bounded : ∀ u image, PowerExchange S E a u image → E u (model.singletons (model.powerset a)) := by
    rintro u image ⟨x, single, setX, subset, _, _⟩
    exact (model.singletons_spec (model.powerset a) u).mpr
      ⟨x, (model.powerset_spec a x).mpr ⟨setX, subset⟩, single⟩
  refine ⟨graph, ⟨⟨spec.functionOn model.pair_exists total unique bounded, ?_, ?_⟩, ?_⟩⟩
  · intro u image value
    obtain ⟨x, _, _, subset, setImage, imageSpec⟩ := (spec.value model.pair_exists).mp value
    apply (model.powerset_spec (model.singletons a) image).mpr
    refine ⟨setImage, ?_⟩
    intro singleton member
    obtain ⟨y, hy, single⟩ := (imageSpec singleton).mp member
    exact (model.singletons_spec a singleton).mpr ⟨y, subset y hy, single⟩
  · intro u v image first second
    obtain ⟨x, singleX, setX, _, _, imageX⟩ := (spec.value model.pair_exists).mp first
    obtain ⟨y, singleY, setY, _, _, imageY⟩ := (spec.value model.pair_exists).mp second
    have same : x = y := by
      apply model.extensional setX setY
      intro z
      obtain ⟨singleton, single⟩ := model.pair_exists z z
      exact (imageX.element single).symm.trans (imageY.element single)
    subst y
    exact model.pair_unique singleX singleY
  · intro image member
    obtain ⟨setImage, subset⟩ := (model.powerset_spec (model.singletons a) image).mp member
    obtain ⟨x, setX, unionSpec⟩ := model.union_exists image
    have xSubset : Subset E x a := by
      intro y hy
      obtain ⟨singleton, hs, element⟩ := (unionSpec y).mp hy
      obtain ⟨z, hz, single⟩ := (model.singletons_spec a singleton).mp (subset singleton hs)
      have same : y = z := ((single y).mp element).elim id id
      exact same.symm ▸ hz
    have imageSpec : SingletonImage E x image := by
      intro singleton
      constructor
      · intro hs
        obtain ⟨y, _, single⟩ := (model.singletons_spec a singleton).mp (subset singleton hs)
        exact ⟨y, (unionSpec y).mpr ⟨singleton, hs, (single y).mpr (.inl rfl)⟩, single⟩
      · rintro ⟨y, hy, single⟩
        obtain ⟨other, member, element⟩ := (unionSpec y).mp hy
        obtain ⟨z, _, otherSingle⟩ := (model.singletons_spec a other).mp (subset other member)
        have same : y = z := ((otherSingle y).mp element).elim id id
        subst z
        exact (model.pair_unique otherSingle single) ▸ member
    obtain ⟨u, singleX⟩ := model.pair_exists x x
    exact ⟨u, (model.singletons_spec (model.powerset a) u).mpr
      ⟨x, (model.powerset_spec a x).mpr ⟨setX, xSubset⟩, singleX⟩,
      (spec.value model.pair_exists).mpr ⟨x, singleX, setX, xSubset, setImage, imageSpec⟩⟩

end PowerGraphs
end OpenTuring.Theory.NF
