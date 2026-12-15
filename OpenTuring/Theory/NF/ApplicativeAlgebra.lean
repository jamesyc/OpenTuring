module
public import OpenTuring.Theory.NF.ApplicativeComposition

/-! Ordinary selectors and composition are constructed from an extensional
internal chart in pure NF. The distinguished base is the unique-point selector;
the equality testers and composition constant are then represented by actual
stratified graphs. No Cantorian-set axiom enters this construction.
-/
@[expose] public section

namespace OpenTuring.Theory.NF
open OpenTuring.Calculus.Applicative

/-- A function has the specified unique argument at which its value is `e`. -/
def UniquePoint {V : Type u} (app : V → V → V) (e f x : V) : Prop :=
  app f x = e ∧ ∀ y, app f y = e → y = x

namespace ExtensionalChart
variable {V : Type u} {E : V → V → Prop} {app : V → V → V}
variable (chart : ExtensionalChart E app)
include chart

private theorem uniquePoint_definable (model : SetModel E) (e : V) :
    Definable E (Fin.cases 1 (fun _ : Fin 1 => 0))
      (fun args => UniquePoint app e (args 0) (args 1)) := by
  letI : Nonempty V := model.nonempty
  let types : Fin 3 → Int := Fin.cases 0 (Fin.cases 1 (fun _ => 0))
  have point := (chart.result_definable e).rename types
    (fun i => if i = 0 then (1 : Fin 3) else 0) (by decide)
  have equal : Definable E types (fun args => args 0 = args 2) :=
    Definable.eq 0 2 (by decide)
  have unique := (point.imp equal).all 0
  exact (chart.result_definable e).and unique

private def Cascade (K : V → V) (e f value : V) : Prop :=
  (∃ x, UniquePoint app e f x ∧ K x = value) ∨
    (¬ (∃ x, UniquePoint app e f x)) ∧ f = value

private theorem cascade_definable (model : SetModel E) (K : V → V) (e : V)
    (constant_defined : Definable E raisingTypes (fun args => K (args 0) = args 1)) :
    Definable E (fun _ : Fin 2 => 0) (fun args => Cascade (app := app) K e (args 0) (args 1)) := by
  letI : Nonempty V := model.nonempty
  let types : Fin 3 → Int := Fin.cases 0 (fun _ => 1)
  have point := (chart.uniquePoint_definable model e).rename types
    (fun i => if i = 0 then (1 : Fin 3) else 0) (by decide)
  have value := constant_defined.rename types
    (fun i => if i = 0 then (0 : Fin 3) else 2) (by decide)
  have yes := (point.and value).ex 0
  have no := (point.ex 0).not
  have equal : Definable E (fun _ : Fin 2 => 1) (fun args => args 0 = args 1) :=
    Definable.eq 0 1 rfl
  have cases := yes.or (no.and equal)
  exact (cases.translate (-1)).retype (fun _ : Fin 2 => 0) (by decide)

/-- The unique-point selector is represented without any unrestricted function
abstraction. Its fixed-point equation is then derived from its graph. -/
theorem cascade (model : SetModel E) (K : V → V) (e : V)
    (constant_defined : Definable E raisingTypes (fun args => K (args 0) = args 1))
    (identity : ∀ x, app e x = x) (constant_ne_identity : ∀x, K x ≠ e) :
    ∃ j, app j j = j ∧ ∀ f x, UniquePoint app e f x → app j f = K x := by
  classical
  have functional (f : V) : ∃ y, Cascade (app := app) K e f y ∧
      ∀ z, Cascade (app := app) K e f z → z = y := by
    by_cases point : ∃x, UniquePoint app e f x
    · obtain ⟨x,hx⟩ := point
      refine ⟨K x, .inl ⟨x,hx,rfl⟩, ?_⟩
      intro z hz
      rcases hz with ⟨y,hy,value⟩ | ⟨none,_⟩
      · have same : y = x := hx.2 y hy.1
        simpa only [same] using value.symm
      · exact False.elim (none ⟨x,hx⟩)
    · exact ⟨f,.inr ⟨point,rfl⟩,fun z hz => hz.elim
        (fun ⟨x,hx,_⟩ => False.elim (point ⟨x,hx⟩)) (fun h => h.2.symm)⟩
  obtain ⟨j,spec⟩ := chart.toApplicativeChart.represent_relation model
    (chart.cascade_definable model K e constant_defined) functional
  have no_identity (f : V) : app j f ≠ e := by
    intro equal
    rcases spec f with ⟨x,_,value⟩ | ⟨none,value⟩
    · exact constant_ne_identity x (value.trans equal)
    · have fe : f = e := value.trans equal
      apply none
      refine ⟨e, ?_, ?_⟩
      · rw [fe]
        exact identity e
      · intro y hy
        rw [fe,identity] at hy
        exact hy
  refine ⟨j,?_,?_⟩
  · rcases spec j with ⟨x,hx,_⟩ | ⟨_,value⟩
    · exact False.elim (no_identity x hx.1)
    · exact value.symm
  · intro f x hx
    rcases spec f with ⟨y,hy,value⟩ | ⟨none,_⟩
    · have same : y = x := hx.2 y hy.1
      simpa only [same] using value.symm
    · exact False.elim (none ⟨x,hx⟩)

/-- A represented equality tester for the fixed-point predicate of a function.
The two result parameters can be assigned independently of the tested function. -/
theorem fixedPointTester (model : SetModel E) (yes no : V) :
    ∃ Q, (∀ a x, app a x = x → app (app Q a) x = yes) ∧
      (∀ a x, app a x ≠ x → app (app Q a) x = no) := by
  classical
  let f : V → V → V := fun a x => if app a x = x then yes else no
  have condition := chart.app_definable.rename applicationTypes
    (fun i => if i = 0 then (0 : Fin 3) else 1) (by decide)
  have yes_defined : Definable E applicationTypes (fun args => args 2 = yes) :=
    Definable.eq_parameter 2 yes
  have no_defined : Definable E applicationTypes (fun args => args 2 = no) :=
    Definable.eq_parameter 2 no
  have defined : Definable E applicationTypes (fun args => f (args 0) (args 1) = args 2) := by
    apply ((condition.and yes_defined).or (condition.not.and no_defined)).congr
    intro args
    change ((app (args 0) (args 1) = args 1 ∧ args 2 = yes) ∨
      (¬app (args 0) (args 1) = args 1) ∧ args 2 = no) ↔ _
    by_cases h : app (args 0) (args 1) = args 1
    · simp only [h,f,ite_true,true_and,not_true_eq_false,false_and,or_false]
      exact eq_comm
    · simp only [h,f,ite_false,false_and,not_false_eq_true,true_and,false_or]
      exact eq_comm
  obtain ⟨Q,spec⟩ := chart.curry model defined
  exact ⟨Q,fun a x h => by simpa only [f,ite_eq_left h] using spec a x,
    fun a x h => by simpa only [f,ite_eq_right h] using spec a x⟩

/-- Pure NF supplies the entire ordinary algebra once the internal extensional
chart has been constructed. The Cantorian-set axiom is not used here. -/
theorem algebra_exists (model : SetModel E) :
    ∃ a : Algebra V, a.app = app ∧
      Definable E raisingTypes (fun args => a.test (args 0) = args 1) := by
  obtain ⟨K,constant,K_defined⟩ := chart.constants model
  obtain ⟨e,identity⟩ := chart.identity model
  obtain ⟨empty,no_member⟩ := model.empty_exists
  obtain ⟨single,single_spec⟩ := model.pair_exists empty empty
  have distinct : empty ≠ single := by
    intro same
    exact no_member empty (same ▸ (single_spec empty).mpr (.inl rfl))
  have constant_ne_identity (x : V) : K x ≠ e := by
    intro same
    have first : x = empty := by rw [←constant x empty,same,identity]
    have second : x = single := by rw [←constant x single,same,identity]
    exact distinct (first.symm.trans second)
  obtain ⟨j,j_fixed,j_selects⟩ := chart.cascade model K e K_defined identity constant_ne_identity
  obtain ⟨Q,test_yes,test_no⟩ := chart.fixedPointTester model e (K j)
  let H : V → V := fun x => app Q (K x)
  have H_defined : Definable E raisingTypes (fun args => H (args 0) = args 1) :=
    chart.toApplicativeChart.read_definable K K_defined Q
  have H_yes (x : V) : app (H x) x = e := test_yes (K x) x (constant x x)
  have H_no (x y : V) (ne : x ≠ y) : app (H x) y = K j :=
    test_no (K x) y (by rw [constant]; exact ne)
  have H_point (x : V) : UniquePoint app e (H x) x := by
    refine ⟨H_yes x,?_⟩
    intro y hy
    by_cases same : y = x
    · exact same
    · exact False.elim (constant_ne_identity j ((H_no x y (Ne.symm same)).symm.trans hy))
  have retrieve (x z : V) : app (app j (H x)) z = x := by
    rw [j_selects (H x) x (H_point x), constant]
  obtain ⟨A,composition⟩ := chart.composition model H H_defined
  have point_ne_base : A ≠ j := by
    intro same
    have calculation := composition j (H empty) single
    rw [same,j_fixed,retrieve,retrieve] at calculation
    exact distinct calculation
  let algebra : Algebra V := {
    app := app
    base := j
    failure := j
    test := H
    yes := fun x z => by rw [H_yes,identity]
    no := fun x y ne z => by rw [H_no x y ne,constant]
    base_fixed := j_fixed
    retrieve := retrieve
    point := A
    point_ne_base := point_ne_base
    composition := composition
    extensional := chart.extensional }
  exact ⟨algebra,rfl,H_defined⟩

end ExtensionalChart
end OpenTuring.Theory.NF
