module
public import OpenTuring.Theory.NF.Applicative
public import OpenTuring.Theory.NF.TypeRaising

/-! The Cantorian range argument for diagonal selectors. The only use of full
CS is the conversion of a proved Cantorian range into its canonical singleton
graph. Both the reverse singleton bijection and the represented readback graph
are constructed from stratified formulas; neither is an extra model field.
-/
@[expose] public section

namespace OpenTuring.Theory.NF
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Cantorian
open OpenTuring.Calculus.Applicative

namespace ApplicativeChart
variable {V : Type u} {E : V → V → Prop} {app : V → V → V}
variable (chart : ApplicativeChart E app)
include chart

/-- An internal canonical singleton graph on the range makes the displayed
readback function homogeneous. The two occurrences of `base` occupy separate
parameter slots of types one and minus one in the resulting formula. -/
theorem readback_definable (model : SetModel E) (base f domain graph : V)
    (range : ∀ y, E y domain ↔ ∃ x, app f x = y)
    (singletons : SingletonGraph E domain graph) :
    Definable E (fun _ : Fin 2 => 0)
      (fun args => app f (app (app base (args 0)) base) = args 1) := by
  letI : Nonempty V := model.nonempty
  let types : Fin 6 → Int := Fin.cases 0 (Fin.cases (-1) (Fin.cases (-1)
    (Fin.cases 0 (Fin.cases 0 (fun _ => 0)))))
  have first := (chart.function_definable base).rename types
    (fun i => if i = 0 then (4 : Fin 6) else 3) (by decide)
  have second := ((chart.argument_definable base).translate (-1)).rename types
    (fun i => if i = 0 then (3 : Fin 6) else 2) (by decide)
  have third := ((chart.function_definable f).translate (-1)).rename types
    (fun i => if i = 0 then (2 : Fin 6) else 1) (by decide)
  have single : Definable E types (fun args => Pair E (args 1) (args 1) (args 0)) :=
    Definable.pair 1 1 0 (by decide) (by decide)
  have canonical : Definable E types (fun args => At E graph (args 5) (args 0)) :=
    Definable.graph_parameter 5 0 (by decide) graph
  have quantified := ((((first.and (second.and (third.and (single.and canonical)))).ex_first).ex_first).ex_first).ex_first
  apply (quantified.retype (fun _ : Fin 2 => 0) (by decide)).congr
  intro args
  change (∃ k, ∃ x, ∃ a, ∃ z,
    app base (args 0) = k ∧ app k base = x ∧ app f x = a ∧
      Pair E a a z ∧ At E graph (args 1) z) ↔ _
  constructor
  · rintro ⟨k,x,a,z,hk,hx,ha,pair,canonical⟩
    have singleton := ((singletons.value model.pair_exists).mp canonical).2
    have same : a = args 1 :=
      ((singleton a).mp ((pair a).mpr (.inl rfl))).elim id id
    rw [hk,hx,ha,same]
  · intro value
    obtain ⟨z,pair⟩ := model.pair_exists (args 1) (args 1)
    refine ⟨app base (args 0), app (app base (args 0)) base, args 1, z,
      rfl, rfl, value, pair, ?_⟩
    apply (singletons.value model.pair_exists).mpr
    exact ⟨(range _).mpr ⟨_,value⟩, pair⟩

/-- The homogeneous readback graph is an actual NF set and therefore gets an
applicative code through the chart. -/
theorem readback_exists (model : SetModel E) (base f domain graph : V)
    (range : ∀ y, E y domain ↔ ∃ x, app f x = y)
    (singletons : SingletonGraph E domain graph) :
    ∃ w, ∀ h, app w h = app f (app (app base h) base) :=
  chart.represent_definable model (chart.readback_definable model base f domain graph range singletons)

end ApplicativeChart

namespace Selector
variable {V : Type u} {E : V → V → Prop}

/-- Under the sample identity, the range is Cantorian by an explicit internal
bijection from its singleton image back to itself. -/
theorem range_cantorian (s : OpenTuring.Calculus.Applicative.Selector V)
    (model : SetModel E) (chart : ApplicativeChart E s.app)
    (test_defined : Definable E raisingTypes (fun args => s.test (args 0) = args 1))
    {f domain : V} (range : ∀ y, E y domain ↔ s.InRange f y)
    (identity : s.SampleIdentity f) : IsCantorian E domain := by
  apply model.cantorian_of_typeRaisingBijection (f := s.read f)
    (chart.read_definable s.test test_defined f)
  · intro a _
    exact (range _).mpr (s.read_in_range f a)
  · intro a b ha hb same
    exact s.read_injective identity ((range a).mp ha) ((range b).mp hb) same
  · intro b hb
    obtain ⟨a,ha,value⟩ := s.read_surjective identity ((range b).mp hb)
    exact ⟨a,(range a).mpr ha,value⟩

/-- Full CS supplies exactly the canonical singleton graph needed to form the
readback function. Its Cantorian antecedent is proved by `range_cantorian`. -/
theorem range_readback (s : OpenTuring.Calculus.Applicative.Selector V)
    (model : SetModel E) (chart : ApplicativeChart E s.app)
    (cs : OpenTuring.SetTheory.Cantorian.Axiom E)
    (test_defined : Definable E raisingTypes (fun args => s.test (args 0) = args 1))
    (f : V) (identity : s.SampleIdentity f) :
    ∃ w, ∀ h, s.app w h = s.app f (s.app (s.app s.base h) s.base) := by
  obtain ⟨domain,range⟩ := chart.range_exists model f
  obtain ⟨graph,singletons⟩ := cs domain (range_cantorian s model chart test_defined range identity)
  exact chart.readback_exists model s.base f domain graph range singletons

/-- A diagonal selector is constructed from NF comprehension, full CS and the
applicative chart. There is no assumed seventh-row equation or readback set. -/
theorem diagonal_exists (s : OpenTuring.Calculus.Applicative.Selector V)
    (model : SetModel E) (chart : ApplicativeChart E s.app)
    (cs : OpenTuring.SetTheory.Cantorian.Axiom E)
    (test_defined : Definable E raisingTypes (fun args => s.test (args 0) = args 1))
    (f : V) : ∃ w, s.toTester.Law f w :=
  s.diagonal_exists (chart.singleton_case model s.base s.failure)
    (range_readback s model chart cs test_defined) f

end Selector
end OpenTuring.Theory.NF
