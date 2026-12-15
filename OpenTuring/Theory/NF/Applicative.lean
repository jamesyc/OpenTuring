module
public import OpenTuring.Theory.NF.Definability
public import OpenTuring.Calculus.Applicative.Selectors

/-! An interface for an internal applicative chart, together with consequences
proved from actual stratified comprehension. Representability is restricted to
functions whose homogeneous graph is an existing set. The interface never
asserts representation of arbitrary external functions.
-/
@[expose] public section

namespace OpenTuring.Theory.NF
open OpenTuring.Logic.Membership
open OpenTuring.Calculus.Applicative

/-- The standard relative typing of application: function codes are one type
above arguments and outputs. -/
def applicationTypes : Fin 3 → Int := Fin.cases 1 (fun _ => 0)

def raisingTypes : Fin 2 → Int := Fin.cases 0 (fun _ => 1)

/-- The data supplied by an internal homogeneous function chart. No existence
claim for a chart is part of the NF model definition. -/
structure ApplicativeChart {V : Type u} (E : V → V → Prop) (app : V → V → V) where
  pair : V → V → V
  pair_injective : ∀ {x y x' y'}, pair x y = pair x' y' → x = x' ∧ y = y'
  pair_definable : Definable E (fun _ : Fin 3 => 0)
    (fun args => pair (args 0) (args 1) = args 2)
  app_definable : Definable E applicationTypes
    (fun args => app (args 0) (args 1) = args 2)
  represent : ∀ (f : V → V),
    (∃ graph, ∀ p, E p graph ↔ ∃ x, pair x (f x) = p) →
    ∃ code, ∀ x, app code x = f x

namespace ApplicativeChart
variable {V : Type u} {E : V → V → Prop} {app : V → V → V}
variable (chart : ApplicativeChart E app)
include chart

/-- A homogeneous definable total function has an internal graph and hence an
applicative representative. The graph is constructed here, not assumed. -/
theorem represent_definable (model : SetModel E) {f : V → V}
    (defined : Definable E (fun _ : Fin 2 => 0) (fun args => f (args 0) = args 1)) :
    ∃ code, ∀ x, app code x = f x := by
  have fbody := defined.rename (fun _ : Fin 3 => 0)
    (fun i => if i = 0 then (1 : Fin 3) else 0) (by decide)
  have pbody := chart.pair_definable.rename (fun _ : Fin 3 => 0)
    (fun i => if i = 0 then (1 : Fin 3) else if i = 1 then 0 else 2) (by decide)
  have body := (fbody.and pbody).ex_first
  have unary := body.ex_first
  have predicate : Definable E (fun _ : Fin 1 => 0)
      (fun args => ∃ x, chart.pair x (f x) = args 0) := by
    apply unary.congr
    intro args
    change (∃ x, ∃ y, f x = y ∧ chart.pair x y = args 0) ↔ _
    exact ⟨fun ⟨x,y,xy,h⟩ => ⟨x, by simpa only [←xy] using h⟩,
      fun ⟨x,h⟩ => ⟨x,f x,rfl,h⟩⟩
  exact chart.represent f (predicate.set_exists model)


/-- A homogeneous definable relation that is total and single-valued receives
an applicative representative. External choice only selects its already unique
values while constructing the proof of its internal graph. -/
theorem represent_relation (model : SetModel E) {R : V → V → Prop}
    (defined : Definable E (fun _ : Fin 2 => 0) (fun args => R (args 0) (args 1)))
    (functional : ∀ x, ∃ y, R x y ∧ ∀ z, R x z → z = y) :
    ∃ code, ∀ x, R x (app code x) := by
  let f : V → V := fun x => Classical.choose (functional x)
  have values (x : V) : R x (f x) ∧ ∀z, R x z → z = f x :=
    Classical.choose_spec (functional x)
  have graph : Definable E (fun _ : Fin 2 => 0) (fun args => f (args 0) = args 1) := by
    apply defined.congr
    intro args
    exact ⟨fun h => ((values _).2 _ h).symm, fun h => h ▸ (values _).1⟩
  obtain ⟨code,spec⟩ := chart.represent_definable model graph
  exact ⟨code,fun x => by rw [spec]; exact (values x).1⟩

/-- Fixing the function-code input produces a homogeneous binary relation. -/
theorem function_definable (f : V) :
    Definable E (fun _ : Fin 2 => 0) (fun args => app f (args 0) = args 1) := by
  exact chart.app_definable.instantiate 1 f


/-- Fixing the argument instead retains the one-step difference between a
function code and its output. -/
theorem argument_definable (x : V) :
    Definable E (Fin.cases 1 (fun _ : Fin 1 => 0))
      (fun args => app (args 0) x = args 1) := by
  let target : Fin 3 → Int := Fin.cases 0 (Fin.cases 1 (fun _ => 0))
  have reordered := chart.app_definable.rename target
    (fun i => if i = 0 then (1 : Fin 3) else if i = 1 then 0 else 2) (by decide)
  exact reordered.instantiate 0 x

/-- The full range of an applicative function is an NF set. -/
theorem range_exists (model : SetModel E) (f : V) : ∃ range, ∀ y, E y range ↔ ∃ x, app f x = y := by
  have defined := (chart.function_definable f).ex_first
  exact defined.set_exists model

/-- Singleton-case functions used in diagonal arguments have homogeneous
stratified graphs and therefore are represented by the chart. -/
theorem singleton_case (model : SetModel E) (base failure u : V) :
    ∃ w, app w base = u ∧ ∀ h, h ≠ base → app w h = failure := by
  classical
  let f : V → V := fun h => if h = base then u else failure
  have defined : Definable E (fun _ : Fin 2 => 0) (fun args => f (args 0) = args 1) := by
    have same : Definable E (fun _ : Fin 2 => 0) (fun args => args 0 = base) :=
      Definable.eq_parameter 0 base
    have yes : Definable E (fun _ : Fin 2 => 0) (fun args => args 1 = u) :=
      Definable.eq_parameter 1 u
    have no : Definable E (fun _ : Fin 2 => 0) (fun args => args 1 = failure) :=
      Definable.eq_parameter 1 failure
    apply ((same.and yes).or (same.not.and no)).congr
    intro args
    by_cases h : args 0 = base
    · simp [h, f, eq_comm]
    · have reverse : base ≠ args 0 := Ne.symm h
      simp [h, reverse, f, eq_comm]
  obtain ⟨w, spec⟩ := chart.represent_definable model defined
  exact ⟨w, by simpa only [f, ite_eq_left rfl] using spec base,
    fun h ne => by simpa only [f, ite_eq_right ne] using spec h⟩

/-- Combining a type-raising function with an applicative function preserves
its one-step type rise. -/
theorem read_definable (test : V → V)
    (test_defined : Definable E raisingTypes (fun args => test (args 0) = args 1))
    (f : V) : Definable E raisingTypes (fun args => app f (test (args 0)) = args 1) := by
  let target : Fin 3 → Int := Fin.cases 1 raisingTypes
  have tester := test_defined.rename target
    (fun i => if i = 0 then (1 : Fin 3) else 0) (by decide)
  have applied := ((chart.function_definable f).translate 1).rename target
    (fun i => if i = 0 then (0 : Fin 3) else 2) (by decide)
  have quantified := (tester.and applied).ex 1
  apply quantified.congr
  intro args
  change (∃ h, test (args 0) = h ∧ app f h = args 1) ↔ _
  exact ⟨fun ⟨h, same, value⟩ => by simpa only [← same] using value,
    fun value => ⟨test (args 0), rfl, value⟩⟩

end ApplicativeChart
end OpenTuring.Theory.NF
