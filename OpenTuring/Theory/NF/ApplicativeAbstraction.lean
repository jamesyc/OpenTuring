module
public import OpenTuring.Theory.NF.Applicative

/-! Stratified abstraction over an extensional internal applicative chart.
Representatives are selected externally only after their internal graphs have
been constructed. Extensionality then proves the exact definability of those
representatives; no object-theory choice principle is used.
-/
@[expose] public section

namespace OpenTuring.Theory.NF
open OpenTuring.Calculus.Applicative

structure ExtensionalChart {V : Type u} (E : V → V → Prop) (app : V → V → V)
    extends ApplicativeChart E app where
  extensional : ∀ f g, (∀ x, app f x = app g x) → f = g

namespace ExtensionalChart
variable {V : Type u} {E : V → V → Prop} {app : V → V → V}
variable (chart : ExtensionalChart E app)
include chart

/-- A family of represented functions has a definable family of codes whenever
its value relation is stratified with one lower type for the bound argument. -/
theorem code_definable {n : Nat} (types : Fin (n+1) → Int) (t : Int)
    (code_type : types 0 = t + 1)
    (codes : (Fin n → V) → V) (values : (Fin n → V) → V → V)
    (spec : ∀ args x, app (codes args) x = values args x)
    (defined : Definable E (Fin.cases t (Fin.cases t types))
      (fun args => values (fun i => args i.succ.succ.succ) (args 1) = args 0)) :
    Definable E types (fun args => codes (fun i => args i.succ) = args 0) := by
  let target : Fin (n+3) → Int := Fin.cases t (Fin.cases t types)
  have applied := (chart.app_definable.translate t).rename target
    (fun i => if i = 0 then (2 : Fin (n+3)) else if i = 1 then 1 else 0) (by
      intro i
      have options : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases options with rfl | rfl | rfl
      · change types 0 = 1 + t
        omega
      · change t = 0 + t
        omega
      · change t = 0 + t
        omega)
  have quantified := (defined.and applied).ex t
  have all := quantified.all t
  apply all.congr
  intro args
  change (∀x, ∃y, values (fun i => args i.succ) x = y ∧ app (args 0) x = y) ↔ _
  constructor
  · intro h
    apply chart.extensional
    intro x
    obtain ⟨y,hy,happ⟩ := h x
    exact (spec _ x).trans (hy.trans happ.symm)
  · intro same x
    refine ⟨values (fun i => args i.succ) x, rfl, ?_⟩
    rw [←same]
    exact spec _ x

/-- Two successive homogeneous abstractions give the usual curried action for
a binary function with relative input types one and zero. -/
theorem curry (model : SetModel E) {f : V → V → V}
    (defined : Definable E applicationTypes (fun args => f (args 0) (args 1) = args 2)) :
    ∃ code, ∀ a x, app (app code a) x = f a x := by
  have reps (a : V) : ∃ code, ∀x, app code x = f a x :=
    chart.toApplicativeChart.represent_definable model (defined.instantiate 1 a)
  let codes : V → V := fun a => Classical.choose (reps a)
  have spec (a x : V) : app (codes a) x = f a x := Classical.choose_spec (reps a) x
  let types : Fin 2 → Int := fun _ => 1
  let target : Fin 4 → Int := Fin.cases 0 (Fin.cases 0 types)
  have body := defined.rename target
    (fun i => if i = 0 then (3 : Fin 4) else if i = 1 then 1 else 0) (by decide)
  have coded := chart.code_definable types 0 (by rfl)
    (fun args : Fin 1 → V => codes (args 0))
    (fun args : Fin 1 → V => f (args 0)) (fun args x => spec (args 0) x) body
  have coded' := (coded.translate (-1)).rename (fun _ : Fin 2 => 0)
    (fun i => if i = 0 then (1 : Fin 2) else 0) (by decide)
  obtain ⟨code, h⟩ := chart.toApplicativeChart.represent_definable model coded'
  exact ⟨code, fun a x => by rw [h]; exact spec a x⟩

/-- Constant functions and the identity are represented by pure homogeneous
stratified graphs. -/
theorem constants (model : SetModel E) :
    ∃ K : V → V, (∀ x y, app (K x) y = x) ∧
      Definable E raisingTypes (fun args => K (args 0) = args 1) := by
  have reps (x : V) : ∃ code, ∀y, app code y = x := by
    have defined : Definable E (fun _ : Fin 2 => 0) (fun args => x = args 1) :=
      (Definable.eq_parameter 1 x).congr (fun _ => eq_comm)
    exact chart.toApplicativeChart.represent_definable model defined
  let K : V → V := fun x => Classical.choose (reps x)
  have spec (x y : V) : app (K x) y = x := Classical.choose_spec (reps x) y
  let types : Fin 2 → Int := Fin.cases 1 (fun _ => 0)
  let target : Fin 4 → Int := Fin.cases 0 (Fin.cases 0 types)
  letI : Nonempty V := model.nonempty
  have body : Definable E target (fun args => args 3 = args 0) :=
    Definable.eq 3 0 (by decide)
  have coded := chart.code_definable types 0 rfl
    (fun args : Fin 1 → V => K (args 0))
    (fun args : Fin 1 → V => fun _ => args 0) (fun args y => spec (args 0) y) body
  have reordered := coded.rename raisingTypes
    (fun i => if i = 0 then (1 : Fin 2) else 0) (by decide)
  exact ⟨K,spec,reordered⟩

theorem identity (model : SetModel E) : ∃ e, ∀x, app e x = x := by
  letI : Nonempty V := model.nonempty
  have defined : Definable E (fun _ : Fin 2 => 0) (fun args => args 0 = args 1) :=
    Definable.eq 0 1 rfl
  exact chart.toApplicativeChart.represent_definable model defined

/-- An output parameter may be fixed independently of the function-code and
argument inputs. -/
theorem result_definable (result : V) :
    Definable E (Fin.cases 1 (fun _ : Fin 1 => 0))
      (fun args => app (args 0) (args 1) = result) := by
  let target : Fin 3 → Int := Fin.cases 0 (Fin.cases 1 (fun _ => 0))
  have reordered := chart.app_definable.rename target
    (fun i => if i = 0 then (1 : Fin 3) else if i = 1 then 2 else 0) (by decide)
  exact reordered.instantiate 0 result

end ExtensionalChart
end OpenTuring.Theory.NF
