module

public import OpenTuring.Theory.NFU.SingletonCardinals
public import OpenTuring.Theory.NFU.TypeRaising
public import OpenTuring.SetTheory.Graphs.SingletonLifting.Cycles
public import OpenTuring.SetTheory.Graphs.SingletonLifting.Cantorian

/-! Finite singleton periods and represented type-raising maps. Full CS is
an explicit hypothesis; no part of the NFU base model assumes it. The
finite-cycle argument itself is shared with the pure NF graph layer.
-/
@[expose] public section
namespace OpenTuring.Theory.NFU
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Membership
open OpenTuring.SetTheory.Cantorian
open NF (Definable)
namespace SetModel
variable {V : Type u} {S : V → Prop} {E : V → V → Prop} [Nonempty V]
variable (model : SetModel S E)

noncomputable def singletonLayers : Nat → V → V
  | 0, source => source
  | n+1, source => model.singletons (singletonLayers n source)

theorem singletonLayers_member (n : Nat) (source y : V) :
    E y (model.singletonLayers n source) ↔
      ∃ x, E x source ∧ model.raiseObject n x = y := by
  induction n generalizing y with
  | zero =>
      change E y source ↔ ∃ x, E x source ∧ x = y
      exact ⟨fun h => ⟨y, h, rfl⟩, fun ⟨_, h, same⟩ => same ▸ h⟩
  | succ n ih =>
      change E y (model.singletons (model.singletonLayers n source)) ↔ _
      constructor
      · intro member
        obtain ⟨z, hz, single⟩ := (model.singletons_spec _ y).mp member
        obtain ⟨x, hx, same⟩ := (ih z).mp hz
        exact ⟨x, hx, (congrArg model.singleton same).trans
          (model.pair_unique (model.singleton_spec z) single)⟩
      · rintro ⟨x, hx, rfl⟩
        exact (model.singletons_spec _ _).mpr
          ⟨model.raiseObject n x, (ih _).mpr ⟨x, hx, rfl⟩, model.singleton_spec _⟩

omit [Nonempty V] in
theorem raiseObject_levels {a b : V}
    (first : ∀ x, ¬Pair E x x a) (second : ∀ x, ¬Pair E x x b)
    (n m : Nat) (same : model.raiseObject n a = model.raiseObject m b) : n = m ∧ a = b := by
  induction n generalizing m with
  | zero =>
      cases m with
      | zero => exact ⟨rfl, same⟩
      | succ m =>
          change a = model.singleton (model.raiseObject m b) at same
          exact (first (model.raiseObject m b)
            (same.symm ▸ model.singleton_spec (model.raiseObject m b))).elim
  | succ n ih =>
      cases m with
      | zero =>
          change model.singleton (model.raiseObject n a) = b at same
          exact (second (model.raiseObject n a)
            (same ▸ model.singleton_spec (model.raiseObject n a))).elim
      | succ m =>
          obtain ⟨indices, objects⟩ := ih m (model.singleton_injective same)
          exact ⟨congrArg Nat.succ indices, objects⟩

theorem singletonLayers_separated {source : V}
    (nonsingleton : ∀ x, E x source → ∀ y, ¬Pair E y y x)
    (n m : Nat) (x : V) (first : E x (model.singletonLayers n source))
    (second : E x (model.singletonLayers m source)) : n = m := by
  obtain ⟨a, ha, first⟩ := (model.singletonLayers_member n source x).mp first
  obtain ⟨b, hb, second⟩ := (model.singletonLayers_member m source x).mp second
  exact (model.raiseObject_levels (nonsingleton a ha) (nonsingleton b hb)
    n m (first.trans second.symm)).1

theorem periodic_strongCantorian (cs : OpenTuring.SetTheory.Cantorian.Axiom E)
    {source : V} (nonsingleton : ∀ x, E x source → ∀ y, ¬Pair E y y x)
    (period : Nat) (positive : 0 < period)
    (cyclic : Equinumerous E (model.singletonLayers period source) source) :
    IsStronglyCantorian E source := by
  exact model.singletonGraphs.cycle_strongCantorian cs
    (fun n => model.singletonLayers n source) period positive
    (fun n => model.singletons_spec (model.singletonLayers n source))
    (fun n m x _ _ first second => model.singletonLayers_separated nonsingleton n m x first second)
    cyclic

theorem singletonLayers_strongCantorian {source : V}
    (strong : IsStronglyCantorian E source) (n : Nat) :
    IsStronglyCantorian E (model.singletonLayers n source) := by
  induction n with
  | zero => exact strong
  | succ n ih => exact model.singletonGraphs.strongCantorian_singletons ih

theorem canonical_raise_defined {source : V} (strong : IsStronglyCantorian E source) (n : Nat) :
    Definable E (fun _ : Fin 2 => 0)
      (fun args => E (args 0) source ∧ model.raiseObject n (args 0) = args 1) := by
  induction n with
  | zero => exact (Definable.mem_parameter 0 source).and (Definable.eq 0 1 rfl)
  | succ n ih =>
      obtain ⟨singleGraph, singleSpec⟩ := model.singletonLayers_strongCantorian strong n
      have previous : Definable E (fun _ : Fin 3 => 0)
          (fun args => E (args 1) source ∧ model.raiseObject n (args 1) = args 0) := by
        have h := ih.rename (fun _ : Fin 3 => 0) (Fin.cases 1 (fun _ => 0)) (fun _ => rfl)
        exact h.congr (fun _ => Iff.rfl)
      have step : Definable E (fun _ : Fin 3 => 0)
          (fun args => At E singleGraph (args 0) (args 2)) :=
        Definable.graph_parameter 0 2 rfl singleGraph
      apply (previous.and step).ex_first.congr
      intro args
      constructor
      · rintro ⟨z, ⟨member, same⟩, value⟩
        obtain ⟨_, singleton⟩ := (singleSpec.value model.pairing).mp value
        exact ⟨member, (congrArg model.singleton same).trans
          (model.pair_unique (model.singleton_spec z) singleton)⟩
      · rintro ⟨member, same⟩
        refine ⟨model.raiseObject n (args 0), ⟨member, rfl⟩,
          (singleSpec.value model.pairing).mpr ⟨?_, ?_⟩⟩
        · exact (model.singletonLayers_member n source _).mpr ⟨args 0, member, rfl⟩
        · change Pair E (model.raiseObject n (args 0)) (model.raiseObject n (args 0)) (args 1)
          change model.singleton (model.raiseObject n (args 0)) = args 1 at same
          exact same ▸ model.singleton_spec (model.raiseObject n (args 0))

theorem canonical_raise_graph {source : V} (strong : IsStronglyCantorian E source) (n : Nat) :
    ∃ graph, S graph ∧ ∀ x y, At E graph x y ↔ E x source ∧ model.raiseObject n x = y := by
  obtain ⟨graph, setGraph, graphSpec⟩ := model.relationGraph_exists
    (R := fun x y => E x source ∧ model.raiseObject n x = y)
    (model.canonical_raise_defined strong n)
  exact ⟨graph, setGraph, fun _ _ => graphSpec.value model.pairing⟩

/-- A map raising types by a finite amount gives an ordinary represented
bijection from the corresponding singleton layer. -/
theorem typed_bijection_graph {source : V} {f : V → V} (amount : Nat)
    (defined : Definable E (Fin.cases 0 (fun _ : Fin 1 => (amount : Int)))
      (fun args => f (args 0) = args 1))
    (into : ∀ x, E x source → E (f x) source)
    (injective : ∀ x y, E x source → E y source → f x = f y → x = y)
    (onto : ∀ y, E y source → ∃ x, E x source ∧ f x = y) :
    ∃ graph, Bijection E (model.singletonLayers amount source) source graph ∧
      ∀ u v, At E graph u v ↔
        ∃ x, E x source ∧ model.raiseObject amount x = u ∧ f x = v := by
  let types : Fin 3 → Int := Fin.cases (-(amount : Int)) (fun _ => 0)
  have member : Definable E types (fun args => E (args 0) source) :=
    Definable.mem_parameter 0 source
  have input : Definable E types
      (fun args => model.raiseObject amount (args 0) = args 1) :=
    model.raiseObject_defined amount 0 1 (by change 0 = -(amount : Int) + amount; omega)
  have output : Definable E types (fun args => f (args 0) = args 2) := by
    have h := (defined.translate (-(amount : Int))).rename types
      (Fin.cases 0 (fun _ => 2)) (by
        intro i
        cases i using Fin.cases with
        | zero => change -(amount : Int) = 0 + -(amount : Int); omega
        | succ i => change 0 = (amount : Int) + -(amount : Int); omega)
    exact h.congr (fun _ => Iff.rfl)
  let R : V → V → Prop := fun u v =>
    ∃ x, E x source ∧ model.raiseObject amount x = u ∧ f x = v
  obtain ⟨graph, _, spec⟩ := model.relationGraph_exists
    (R := R) (member.and (input.and output)).ex_first
  have total : ∀ u, E u (model.singletonLayers amount source) → ∃ v, R u v := by
    intro u hu
    obtain ⟨x, hx, same⟩ := (model.singletonLayers_member amount source u).mp hu
    exact ⟨f x, x, hx, same, rfl⟩
  have unique : ∀ u v w, R u v → R u w → v = w := by
    rintro u v w ⟨x, hx, xu, xv⟩ ⟨y, hy, yu, yw⟩
    have same := model.raiseObject_injective amount (xu.trans yu.symm)
    subst y
    exact xv.symm.trans yw
  have bounded : ∀ u v, R u v → E u (model.singletonLayers amount source) := by
    rintro u v ⟨x, hx, same, _⟩
    exact (model.singletonLayers_member amount source u).mpr ⟨x, hx, same⟩
  refine ⟨graph, ⟨⟨spec.functionOn model.pairing total unique bounded, ?_, ?_⟩, ?_⟩,
    fun _ _ => spec.value model.pairing⟩
  · intro u v value
    obtain ⟨x, hx, _, same⟩ := (spec.value model.pairing).mp value
    exact same ▸ into x hx
  · intro u v w first second
    obtain ⟨x, hx, xu, xw⟩ := (spec.value model.pairing).mp first
    obtain ⟨y, hy, yv, yw⟩ := (spec.value model.pairing).mp second
    have same := injective x y hx hy (xw.trans yw.symm)
    subst y
    exact xu.symm.trans yv
  · intro y hy
    obtain ⟨x, hx, same⟩ := onto y hy
    exact ⟨model.raiseObject amount x,
      (model.singletonLayers_member amount source _).mpr ⟨x, hx, rfl⟩,
      (spec.value model.pairing).mpr ⟨x, hx, rfl, same⟩⟩

include model in
/-- Full CS turns a positive type-raising permutation of a represented
nonsingleton collection into a homogeneous definable map on that collection. -/
theorem periodic_function_defined (cs : OpenTuring.SetTheory.Cantorian.Axiom E)
    {source : V} {f : V → V}
    (nonsingleton : ∀ x, E x source → ∀ y, ¬Pair E y y x)
    (amount : Nat) (positive : 0 < amount)
    (defined : Definable E (Fin.cases 0 (fun _ : Fin 1 => (amount : Int)))
      (fun args => f (args 0) = args 1))
    (into : ∀ x, E x source → E (f x) source)
    (injective : ∀ x y, E x source → E y source → f x = f y → x = y)
    (onto : ∀ y, E y source → ∃ x, E x source ∧ f x = y) :
    Definable E (fun _ : Fin 2 => 0)
      (fun args => E (args 0) source ∧ f (args 0) = args 1) := by
  obtain ⟨graph, bijective, graphSpec⟩ := model.typed_bijection_graph amount defined into injective onto
  have strong := model.periodic_strongCantorian cs nonsingleton amount positive ⟨graph, bijective⟩
  have canonical := model.canonical_raise_defined strong amount
  have input : Definable E (fun _ : Fin 3 => 0)
      (fun args => E (args 1) source ∧ model.raiseObject amount (args 1) = args 0) := by
    have h := canonical.rename (fun _ : Fin 3 => 0) (Fin.cases 1 (fun _ => 0)) (fun _ => rfl)
    exact h.congr (fun _ => Iff.rfl)
  have output : Definable E (fun _ : Fin 3 => 0)
      (fun args => At E graph (args 0) (args 2)) := Definable.graph_parameter 0 2 rfl graph
  apply (input.and output).ex_first.congr
  intro args
  constructor
  · rintro ⟨u, ⟨member, single⟩, value⟩
    obtain ⟨x, _, single', same⟩ := (graphSpec u (args 1)).mp value
    have equality := model.raiseObject_injective amount (single.trans single'.symm)
    change args 0 = x at equality
    exact ⟨member, (congrArg f equality).trans same⟩
  · rintro ⟨member, same⟩
    exact ⟨model.raiseObject amount (args 0), ⟨member, rfl⟩,
      (graphSpec _ _).mpr ⟨args 0, member, rfl, same⟩⟩

end SetModel
end OpenTuring.Theory.NFU
