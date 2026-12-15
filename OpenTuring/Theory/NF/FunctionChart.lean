module
public import OpenTuring.Theory.NF.CodedFunctions
public import OpenTuring.Theory.NF.DefinableBijection
public import OpenTuring.Theory.NF.HomogeneousPair
public import OpenTuring.Theory.NF.ApplicativeAbstraction

/-! Construction of the full extensional applicative chart from a homogeneous
ordered pair. Characteristic functions inject the universe into the set of
all total function graphs; least closure constructs the required bijection.
No representability principle is added to the NF model fields. -/
@[expose] public section

namespace OpenTuring.Theory.NF
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Membership

variable {V : Type u} {E : V → V → Prop}

namespace SetModel
variable (model : SetModel E)
include model

theorem extensionalChart_of_homogeneousPair (pair : V → V → V)
    (injective : ∀ {x y x' y'}, pair x y = pair x' y' → x = x' ∧ y = y')
    (defined : Definable E (fun _ : Fin 3 => 0) (fun args => pair (args 0) (args 1) = args 2)) :
    ∃ app : V → V → V, Nonempty (ExtensionalChart E app) := by
  classical
  letI := model.nonempty
  obtain ⟨no, emptySpec⟩ := model.empty_exists
  obtain ⟨yes, singleton⟩ := model.pair_exists no no
  have distinct : yes ≠ no := by
    intro same
    exact emptySpec no (same ▸ (singleton no).mpr (.inl rfl))
  have graphDefined : Definable E (fun _ : Fin 1 => 0)
      (fun args => TotalGraph E pair (args 0)) := defined.totalGraph 0
  obtain ⟨functions, functionSpec⟩ := graphDefined.set_exists model
  let characteristic : V → V := fun x => (model.characteristic_exists defined yes no x).choose
  have characteristicSpec (x : V) : CharacteristicGraph E pair yes no x (characteristic x) :=
    (model.characteristic_exists defined yes no x).choose_spec
  have characteristicInto (x : V) : E (characteristic x) functions :=
    (functionSpec _).mpr ((characteristicSpec x).totalGraph injective)
  have characteristicInjective (x y : V) (same : characteristic x = characteristic y) : x = y :=
    (characteristicSpec x).injective model.extensional injective distinct (same.symm ▸ characteristicSpec y)
  have characteristicDefined : Definable E (fun _ : Fin 2 => 0)
      (fun args => characteristic (args 0) = args 1) := by
    have spec : Definable E (fun _ : Fin 2 => 0)
        (fun args => CharacteristicGraph E pair yes no (args 0) (args 1)) :=
      defined.characteristicGraph yes no 0 1 rfl
    exact spec.congr (fun args =>
      ⟨fun h => (characteristicSpec (args 0)).unique model.extensional h,
        fun same => same ▸ characteristicSpec (args 0)⟩)
  obtain ⟨chart, into, oneToOne, onto, chartDefined⟩ := model.bijection_of_definable_injection
    functions characteristic characteristicDefined characteristicInjective characteristicInto
  have chartGraph (a : V) : TotalGraph E pair (chart a) := (functionSpec _).mp (into a)
  let app : V → V → V := fun a x => (chartGraph a).value x
  have appDefined : Definable E applicationTypes (fun args => app (args 0) (args 1) = args 2) := by
    let types : Fin 4 → Int := Fin.cases 1 applicationTypes
    have chartValue : Definable E types (fun args => chart (args 1) = args 0) := by
      have h := (chartDefined.translate 1).rename types
        (Fin.cases (1 : Fin 4) (fun _ => 0)) (by decide)
      exact h.congr (fun _ => Iff.rfl)
    have functionValue : Definable E types
        (fun args => E (pair (args 2) (args 3)) (args 0)) := defined.codedAt 0 2 3 rfl rfl
    apply (chartValue.and functionValue).ex_first.congr
    intro args
    change (∃ g, chart (args 0) = g ∧ E (pair (args 1) (args 2)) g) ↔ _
    constructor
    · rintro ⟨g, same, member⟩
      exact (chartGraph (args 0)).value_eq (same.symm ▸ member)
    · intro same
      refine ⟨chart (args 0), rfl, ?_⟩
      exact same ▸ (chartGraph (args 0)).value_spec (args 1)
  refine ⟨app, ⟨⟨⟨pair, injective, defined, appDefined, ?_⟩, ?_⟩⟩⟩
  · intro f represented
    obtain ⟨graph, graphSpec⟩ := represented
    have total : TotalGraph E pair graph := FunctionGraph.totalGraph injective graphSpec
    obtain ⟨a, code⟩ := onto graph ((functionSpec graph).mpr total)
    refine ⟨a, fun x => ?_⟩
    apply (chartGraph a).value_eq
    rw [code]
    exact (graphSpec _).mpr ⟨x, rfl⟩
  · intro a b same
    apply oneToOne a b
    exact TotalGraph.ext model.extensional (chartGraph a) (chartGraph b) same

/-- A represented injection omitting a point yields the full chart, including
its extensionality and representation of every internal total graph. -/
theorem extensionalChart_of_universeInjection {universalSet graph marker : V}
    (universal : ∀ x, E x universalSet) (injection : Injection E universalSet universalSet graph)
    (omitted : ∀ x, ¬At E graph x marker) :
    ∃ app : V → V → V, Nonempty (ExtensionalChart E app) := by
  obtain ⟨pair, injective, defined⟩ := model.homogeneousPair_of_universeInjection universal injection omitted
  exact model.extensionalChart_of_homogeneousPair pair injective defined

end SetModel
end OpenTuring.Theory.NF
