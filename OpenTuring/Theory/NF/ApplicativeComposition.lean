module
public import OpenTuring.Theory.NF.ApplicativeAbstraction

/-! A composition combinator for any definable type-raising operation. This
construction works in pure NF and abstracts three arguments over actual
homogeneous graphs. It is independent of the Cantorian-set axiom.
-/
@[expose] public section

namespace OpenTuring.Theory.NF.ExtensionalChart
variable {V : Type u} {E : V → V → Prop} {app : V → V → V}
variable (chart : ExtensionalChart E app)
include chart

private def compositionTypes : Fin 4 → Int :=
  Fin.cases 2 (Fin.cases 1 (Fin.cases 0 (fun _ => 0)))

private theorem composition_values_definable (test : V → V)
    (defined : Definable E raisingTypes (fun args => test (args 0) = args 1)) :
    Definable E compositionTypes
      (fun args => app (app (args 0) (test (args 2))) (app (args 1) (args 2)) = args 3) := by
  let types : Fin 7 → Int := Fin.cases 0 (Fin.cases 1 (Fin.cases 1 compositionTypes))
  have test_step := defined.rename types
    (fun i => if i = 0 then (5 : Fin 7) else 2) (by decide)
  have first := (chart.app_definable.translate 1).rename types
    (fun i => if i = 0 then (3 : Fin 7) else if i = 1 then 2 else 1) (by decide)
  have second := chart.app_definable.rename types
    (fun i => if i = 0 then (4 : Fin 7) else if i = 1 then 5 else 0) (by decide)
  have third := chart.app_definable.rename types
    (fun i => if i = 0 then (1 : Fin 7) else if i = 1 then 0 else 6) (by decide)
  have quantified := (((test_step.and (first.and (second.and third))).ex 0).ex 1).ex 1
  apply quantified.congr
  intro args
  change (∃ h, ∃ u, ∃ v,
    test (args 2) = h ∧ app (args 0) h = u ∧ app (args 1) (args 2) = v ∧
      app u v = args 3) ↔ _
  constructor
  · rintro ⟨h,u,v,hh,hu,hv,result⟩
    rw [hh,hu,hv]
    exact result
  · intro result
    exact ⟨test (args 2), app (args 0) (test (args 2)), app (args 1) (args 2),
      rfl,rfl,rfl,result⟩

/-- Three represented abstractions give the action `A c d x = c (test x) (d x)`. -/
theorem composition (model : SetModel E) (test : V → V)
    (defined : Definable E raisingTypes (fun args => test (args 0) = args 1)) :
    ∃ A, ∀ c d x, app (app (app A c) d) x = app (app c (test x)) (app d x) := by
  have body := chart.composition_values_definable test defined
  have reps (c d : V) : ∃ code, ∀x, app code x = app (app c (test x)) (app d x) :=
    chart.toApplicativeChart.represent_definable model
      (((body.instantiate 2 c).instantiate 1 d).retype (fun _ : Fin 2 => 0) (by decide))
  let codes : V → V → V := fun c d => Classical.choose (reps c d)
  have spec (c d x : V) : app (codes c d) x = app (app c (test x)) (app d x) :=
    Classical.choose_spec (reps c d) x
  let types : Fin 3 → Int := Fin.cases 1 (Fin.cases 2 (fun _ => 1))
  let target : Fin 5 → Int := Fin.cases 0 (Fin.cases 0 types)
  have values := body.rename target
    (fun i => if i = 0 then (3 : Fin 5) else if i = 1 then 4 else if i = 2 then 1 else 0)
    (by decide)
  have coded := chart.code_definable types 0 rfl
    (fun args : Fin 2 → V => codes (args 0) (args 1))
    (fun args : Fin 2 → V => fun x => app (app (args 0) (test x)) (app (args 1) x))
    (fun args x => spec (args 0) (args 1) x) values
  have reorder := (coded.translate (-1)).rename applicationTypes
    (fun i => if i = 0 then (2 : Fin 3) else if i = 1 then 0 else 1) (by decide)
  obtain ⟨A,h⟩ := chart.curry model reorder
  exact ⟨A, fun c d x => by rw [h]; exact spec c d x⟩

end OpenTuring.Theory.NF.ExtensionalChart
