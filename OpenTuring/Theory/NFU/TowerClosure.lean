module
public import OpenTuring.Theory.NFU.Definability
public import OpenTuring.Logic.StratifiedDefinitions.FinitePredicates
public import OpenTuring.SetTheory.Cardinal.ExponentialTower
import OpenTuring.SetTheory.Membership.TaggedInduction

/-! Five simultaneous least internal families for a homogeneous edge.
Their induction principle is proved with actual comprehension sets for each
admissible property. The five indices are external finite syntax only. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.TowerClosure
open OpenTuring.SetTheory.Cardinal.ExponentialTower
open NF (Definable)

variable {V : Type u} {E : V → V → Prop} [Nonempty V]

def tags : List Tag := [.zero,.one,.two,.three,.four]

theorem tags_complete (tag : Tag) : tag ∈ tags := by cases tag <;> simp [tags]

def family (a b c d e : V) : Tag → V
  | .zero => a | .one => b | .two => c | .three => d | .four => e

def Includes (base : V → Prop) (sets : Tag → V) : Prop :=
  ∀x, base x → E x (sets .zero)

def Closed (edge : V → V → Prop) (sets : Tag → V) : Prop :=
  ∀x y, edge x y → ∀tag, E x (sets tag) → E y (sets tag.next)

def Least (base : V → Prop) (edge : V → V → Prop) (x : V) (tag : Tag) : Prop :=
  ∀a b c d e, Includes (E := E) base (family a b c d e) →
    Closed (E := E) edge (family a b c d e) → E x (family a b c d e tag)

def Admissible (P : V → Tag → Prop) : Prop :=
  ∀tag, Definable E (fun _ : Fin 1 => 0) (fun args => P (args 0) tag)

private def candidateTypes : Fin 6 → Int :=
  Fin.cases 1 (Fin.cases 1 (Fin.cases 1 (Fin.cases 1 (Fin.cases 1 (fun _ => 0)))))

private theorem includes_defined {base : V → Prop}
    (defined : Definable E (fun _ : Fin 1 => 0) (fun args => base (args 0))) :
    Definable E candidateTypes (fun args =>
      Includes (E := E) base (family (args 4) (args 3) (args 2) (args 1) (args 0))) := by
  let inner : Fin 7 → Int := Fin.cases 0 candidateTypes
  have seed : Definable E inner (fun args => base (args 0)) :=
    (defined.rename inner (fun _ => 0) (by intro i; rfl)).congr (fun _ => Iff.rfl)
  have member : Definable E inner (fun args => E (args 0) (args 5)) := Definable.mem 0 5 rfl
  exact (seed.imp member).all_first

private theorem closed_defined {edge : V → V → Prop}
    (defined : Definable E (fun _ : Fin 2 => 0) (fun args => edge (args 0) (args 1))) :
    Definable E candidateTypes (fun args =>
      Closed (E := E) edge (family (args 4) (args 3) (args 2) (args 1) (args 0))) := by
  let inner : Fin 8 → Int := Fin.cases 0 (Fin.cases 0 candidateTypes)
  have relation : Definable E inner (fun args => edge (args 1) (args 0)) :=
    (defined.rename inner (Fin.cases (1 : Fin 8) (fun _ => 0))
      (by intro i; cases i using Fin.cases <;> rfl)).congr (fun _ => Iff.rfl)
  let index : Tag → Fin 8 := fun tag => match tag with
    | .zero => 6 | .one => 5 | .two => 4 | .three => 3 | .four => 2
  have each (tag : Tag) : Definable E inner (fun args =>
      E (args 1) (family (args 6) (args 5) (args 4) (args 3) (args 2) tag) →
      E (args 0) (family (args 6) (args 5) (args 4) (args 3) (args 2) tag.next)) := by
    have source : Definable E inner (fun args => E (args 1) (args (index tag))) :=
      Definable.mem 1 (index tag) (by cases tag <;> rfl)
    have target : Definable E inner (fun args => E (args 0) (args (index tag.next))) :=
      Definable.mem 0 (index tag.next) (by cases tag <;> rfl)
    exact (source.imp target).congr (by intro args; cases tag <;> rfl)
  have all := Definable.finite_all tags tags_complete each
  exact (relation.imp all).all_first.all_first

theorem least_defined {base : V → Prop} {edge : V → V → Prop}
    (baseDefined : Definable E (fun _ : Fin 1 => 0) (fun args => base (args 0)))
    (edgeDefined : Definable E (fun _ : Fin 2 => 0) (fun args => edge (args 0) (args 1)))
    (tag : Tag) : Definable E (fun _ : Fin 1 => 0)
      (fun args => Least (E := E) base edge (args 0) tag) := by
  let index : Fin 6 := match tag with
    | .zero => 4 | .one => 3 | .two => 2 | .three => 1 | .four => 0
  have member : Definable E candidateTypes (fun args => E (args 5) (args index)) :=
    Definable.mem 5 index (by cases tag <;> rfl)
  have body := (includes_defined baseDefined).imp ((closed_defined edgeDefined).imp member)
  exact body.all_first.all_first.all_first.all_first.all_first.congr
    (by intro args; cases tag <;> rfl)

structure Model (base : V → Prop) (edge : V → V → Prop) where
  sets : Tag → V
  specification : ∀x tag, E x (sets tag) ↔ Least (E := E) base edge x tag

noncomputable def construct {S : V → Prop} (model : SetModel S E)
    {base : V → Prop} {edge : V → V → Prop}
    (baseDefined : Definable E (fun _ : Fin 1 => 0) (fun args => base (args 0)))
    (edgeDefined : Definable E (fun _ : Fin 2 => 0) (fun args => edge (args 0) (args 1))) :
    Model (E := E) base edge := by
  have existence (tag : Tag) : ∃a, S a ∧ ∀x, E x a ↔ Least (E := E) base edge x tag :=
    model.set_exists (P := fun x => Least (E := E) base edge x tag)
      (least_defined baseDefined edgeDefined tag)
  exact ⟨fun tag => (existence tag).choose, fun x tag => (existence tag).choose_spec.2 x⟩

namespace Model
variable {base : V → Prop} {edge : V → V → Prop} (m : Model (E := E) base edge)

def holds (x : V) (tag : Tag) : Prop := E x (m.sets tag)

omit [Nonempty V] in
theorem first {x : V} (seed : base x) : m.holds x .zero :=
  (m.specification x .zero).mpr (fun _ _ _ _ _ includes _ => includes x seed)

omit [Nonempty V] in
theorem next {x y : V} {tag : Tag} (tagged : m.holds x tag) (relation : edge x y) :
    m.holds y tag.next := by
  apply (m.specification y tag.next).mpr
  intro a b c d e includes closed
  exact closed x y relation tag ((m.specification x tag).mp tagged a b c d e includes closed)

omit [Nonempty V] in
theorem least {sets : Tag → V} (includes : Includes (E := E) base sets)
    (closed : Closed (E := E) edge sets) {x : V} {tag : Tag} (tagged : m.holds x tag) :
    E x (sets tag) := by
  have same : family (sets .zero) (sets .one) (sets .two) (sets .three) (sets .four) = sets := by
    funext t; cases t <;> rfl
  have result := (m.specification x tag).mp tagged
    (sets .zero) (sets .one) (sets .two) (sets .three) (sets .four)
  rw [same] at result
  exact result includes closed

omit [Nonempty V] in
theorem holds_defined (tag : Tag) :
    Definable E (fun _ : Fin 1 => 0) (fun args => m.holds (args 0) tag) :=
  Definable.mem_parameter 0 (m.sets tag)

omit [Nonempty V] in
theorem induction {S : V → Prop} (model : SetModel S E) (P : V → Tag → Prop)
    (defined : Admissible (E := E) P) (seed : ∀x, base x → P x .zero)
    (advance : ∀x y tag, m.holds x tag → P x tag → edge x y → P y tag.next)
    (x : V) (tag : Tag) (tagged : m.holds x tag) : P x tag := by
  apply SetTheory.Membership.tagged_induction E base edge
    Tag.zero Tag.next m.holds m.first (fun relation prior => m.next prior relation) @m.least P ?_
    seed (fun a b t rel prior ih => advance a b t prior ih rel) x tag tagged
  intro t
  obtain ⟨a, _, spec⟩ := model.set_exists (P := fun y => m.holds y t ∧ P y t)
    ((m.holds_defined t).and (defined t))
  exact ⟨a, spec⟩

def OneStep (x : V) (tag : Tag) : Prop :=
  (tag = .zero ∧ base x) ∨ ∃y, m.holds y tag.previous ∧ edge y x

theorem oneStep_defined
    (baseDefined : Definable E (fun _ : Fin 1 => 0) (fun args => base (args 0)))
    (edgeDefined : Definable E (fun _ : Fin 2 => 0) (fun args => edge (args 0) (args 1)))
    (tag : Tag) : Definable E (fun _ : Fin 1 => 0) (fun args => m.OneStep (args 0) tag) := by
  have prior : Definable E (fun _ : Fin 2 => 0) (fun args => m.holds (args 0) tag.previous) :=
    Definable.mem_parameter 0 (m.sets tag.previous)
  have image := (prior.and edgeDefined).ex_first
  exact ((Definable.proposition (tag = .zero)).and baseDefined).or image

omit [Nonempty V] in
theorem of_oneStep {x : V} {tag : Tag} (step : m.OneStep x tag) : m.holds x tag := by
  rcases step with ⟨rfl,seed⟩ | ⟨y,tagged,relation⟩
  · exact m.first seed
  · simpa only [Tag.next_previous] using m.next tagged relation

theorem inverse {S : V → Prop} (model : SetModel S E)
    (baseDefined : Definable E (fun _ : Fin 1 => 0) (fun args => base (args 0)))
    (edgeDefined : Definable E (fun _ : Fin 2 => 0) (fun args => edge (args 0) (args 1)))
    {x : V} {tag : Tag} (tagged : m.holds x tag) : m.OneStep x tag := by
  exact m.induction model m.OneStep (m.oneStep_defined baseDefined edgeDefined)
    (fun _ hy => .inl ⟨rfl, hy⟩)
    (fun y _ _ prior _ relation => .inr ⟨y, by simpa only [Tag.previous_next] using prior, relation⟩)
    x tag tagged

end Model
end OpenTuring.Theory.NFU.TowerClosure
