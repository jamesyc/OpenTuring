module

public import OpenTuring.Theory.NF.Definability
public import OpenTuring.Theory.NF.Operations
public import OpenTuring.SetTheory.Cardinal.TaggedDescent
import OpenTuring.SetTheory.Membership.TaggedInduction

/-! A cyclic least relation represented by three internal sets. Quantifying
three candidate sets avoids any external well-foundedness assumption. Its
induction rule accepts exactly componentwise stratified definable properties.
-/

@[expose] public section
namespace OpenTuring.Theory.NF.TaggedClosure
open OpenTuring.SetTheory.Cardinal.TaggedDescent

variable {V : Type u} {E : V → V → Prop}

def family (a b c : V) : Tag → V
  | .zero => a
  | .one => b
  | .two => c

def Includes (base : V → Prop) (sets : Tag → V) : Prop :=
  ∀ x, base x → E x (sets .one)

def Closed (edge : V → V → Prop) (sets : Tag → V) : Prop :=
  ∀ x y, edge x y → ∀ tag, E x (sets tag) → E y (sets tag.next)

def Least (base : V → Prop) (edge : V → V → Prop) (x : V) (tag : Tag) : Prop :=
  ∀ a b c, Includes (E := E) base (family a b c) → Closed (E := E) edge (family a b c) →
    E x (family a b c tag)

def Admissible (P : V → Tag → Prop) : Prop :=
  ∀ tag, Definable E (fun _ : Fin 1 => 0) (fun args => P (args 0) tag)

private def candidateTypes : Fin 4 → Int :=
  Fin.cases 1 (Fin.cases 1 (Fin.cases 1 (fun _ => 0)))

private theorem includes_definable [Nonempty V] {base : V → Prop}
    (defined : Definable E (fun _ : Fin 1 => 0) (fun args => base (args 0))) :
    Definable E candidateTypes (fun args => Includes (E := E) base (family (args 2) (args 1) (args 0))) := by
  let inner : Fin 5 → Int := Fin.cases 0 candidateTypes
  have seed : Definable E inner (fun args => base (args 0)) :=
    (defined.rename inner (fun _ => 0) (by intro i; rfl)).congr (fun _ => Iff.rfl)
  have member : Definable E inner (fun args => E (args 0) (args 2)) :=
    Definable.mem 0 2 rfl
  exact (Definable.all 0 (seed.imp member)).congr (fun _ => Iff.rfl)

private theorem closed_definable [Nonempty V] {edge : V → V → Prop}
    (defined : Definable E (fun _ : Fin 2 => 0) (fun args => edge (args 0) (args 1))) :
    Definable E candidateTypes (fun args => Closed (E := E) edge (family (args 2) (args 1) (args 0))) := by
  let inner : Fin 6 → Int := Fin.cases 0 (Fin.cases 0 candidateTypes)
  have relation : Definable E inner (fun args => edge (args 1) (args 0)) := by
    have h := defined.rename inner (Fin.cases (1 : Fin 6) (fun _ => 0)) (by
      intro i; cases i using Fin.cases <;> rfl)
    exact h.congr (fun _ => Iff.rfl)
  have p₀ : Definable E inner (fun args => E (args 1) (args 4) → E (args 0) (args 3)) :=
    (Definable.mem 1 4 rfl).imp (Definable.mem 0 3 rfl)
  have p₁ : Definable E inner (fun args => E (args 1) (args 3) → E (args 0) (args 2)) :=
    (Definable.mem 1 3 rfl).imp (Definable.mem 0 2 rfl)
  have p₂ : Definable E inner (fun args => E (args 1) (args 2) → E (args 0) (args 4)) :=
    (Definable.mem 1 2 rfl).imp (Definable.mem 0 4 rfl)
  have finite : Definable E inner (fun args => edge (args 1) (args 0) →
      ∀ tag, E (args 1) (family (args 4) (args 3) (args 2) tag) →
        E (args 0) (family (args 4) (args 3) (args 2) tag.next)) :=
    (relation.imp (p₀.and (p₁.and p₂))).congr (by
      intro args
      constructor
      · intro h edge tag; cases tag with
        | zero => exact (h edge).1
        | one => exact (h edge).2.1
        | two => exact (h edge).2.2
      · intro h edge; exact ⟨h edge .zero, h edge .one, h edge .two⟩)
  exact (Definable.all 0 (Definable.all 0 finite)).congr (fun _ => Iff.rfl)

theorem least_definable [Nonempty V] {base : V → Prop} {edge : V → V → Prop}
    (baseDefined : Definable E (fun _ : Fin 1 => 0) (fun args => base (args 0)))
    (edgeDefined : Definable E (fun _ : Fin 2 => 0) (fun args => edge (args 0) (args 1)))
    (tag : Tag) : Definable E (fun _ : Fin 1 => 0) (fun args => Least (E := E) base edge (args 0) tag) := by
  let index : Fin 4 := match tag with | .zero => 2 | .one => 1 | .two => 0
  have member : Definable E candidateTypes (fun args => E (args 3) (args index)) :=
    Definable.mem 3 index (by cases tag <;> rfl)
  have body := (includes_definable baseDefined).imp ((closed_definable edgeDefined).imp member)
  have quantified := body.all_first.all_first.all_first
  exact quantified.congr (by intro args; cases tag <;> rfl)

structure Model (base : V → Prop) (edge : V → V → Prop) where
  sets : Tag → V
  specification : ∀ x tag, E x (sets tag) ↔ Least (E := E) base edge x tag

noncomputable def construct (model : SetModel E) {base : V → Prop} {edge : V → V → Prop}
    (baseDefined : Definable E (fun _ : Fin 1 => 0) (fun args => base (args 0)))
    (edgeDefined : Definable E (fun _ : Fin 2 => 0) (fun args => edge (args 0) (args 1))) :
    Model (E := E) base edge := by
  letI := model.nonempty
  have existsSet (tag : Tag) : ∃ a, ∀ x, E x a ↔ Least (E := E) base edge x tag :=
    (least_definable baseDefined edgeDefined tag).set_exists model
  exact ⟨fun tag => (existsSet tag).choose, fun x tag => (existsSet tag).choose_spec x⟩

namespace Model
variable {base : V → Prop} {edge : V → V → Prop} (m : Model (E := E) base edge)

def holds (x : V) (tag : Tag) : Prop := E x (m.sets tag)

theorem first {x : V} (seed : base x) : m.holds x .one :=
  (m.specification x .one).mpr (fun _ _ _ includes _ => includes x seed)

theorem next {x y : V} {tag : Tag} (relation : edge x y) (tagged : m.holds x tag) :
    m.holds y tag.next := by
  apply (m.specification y tag.next).mpr
  intro a b c includes closed
  exact closed x y relation tag ((m.specification x tag).mp tagged a b c includes closed)

theorem least {sets : Tag → V} (includes : Includes (E := E) base sets)
    (closed : Closed (E := E) edge sets) {x : V} {tag : Tag} (tagged : m.holds x tag) : E x (sets tag) := by
  have same : family (sets .zero) (sets .one) (sets .two) = sets := by funext t; cases t <;> rfl
  have result := (m.specification x tag).mp tagged (sets .zero) (sets .one) (sets .two)
  rw [same] at result
  exact result includes closed

theorem holds_definable (tag : Tag) :
    Definable E (fun _ : Fin 1 => 0) (fun args => m.holds (args 0) tag) :=
  Definable.mem_parameter 0 (m.sets tag)

/-- Every admitted component property supplies actual internal sets for the
simultaneous induction. -/
theorem induction (model : SetModel E) (P : V → Tag → Prop) (defined : Admissible (E := E) P)
    (seed : ∀ x, base x → P x .one)
    (advance : ∀ x y tag, edge x y → m.holds x tag → P x tag → P y tag.next)
    (x : V) (tag : Tag) (tagged : m.holds x tag) : P x tag := by
  exact SetTheory.Membership.tagged_induction E base edge
    Tag.one Tag.next m.holds m.first m.next @m.least P
    (fun t => ((m.holds_definable t).and (defined t)).set_exists model)
    seed advance x tag tagged

def OneStep (x : V) (tag : Tag) : Prop :=
  (base x ∧ tag = .one) ∨ ∃ y, m.holds y tag.previous ∧ edge y x

theorem oneStep_definable (model : SetModel E)
    (baseDefined : Definable E (fun _ : Fin 1 => 0) (fun args => base (args 0)))
    (edgeDefined : Definable E (fun _ : Fin 2 => 0) (fun args => edge (args 0) (args 1)))
    (tag : Tag) : Definable E (fun _ : Fin 1 => 0) (fun args => m.OneStep (args 0) tag) := by
  letI := model.nonempty
  have prior : Definable E (fun _ : Fin 2 => 0) (fun args => m.holds (args 0) tag.previous) :=
    Definable.mem_parameter 0 (m.sets tag.previous)
  have image : Definable E (fun _ : Fin 1 => 0)
      (fun args => ∃ y, m.holds y tag.previous ∧ edge y (args 0)) :=
    (prior.and edgeDefined).ex_first
  have seed : Definable E (fun _ : Fin 1 => 0) (fun args => base (args 0) ∧ tag = .one) := by
    cases tag with
    | zero => exact Definable.falsity.congr (by intro args; simp)
    | two => exact Definable.falsity.congr (by intro args; simp)
    | one => exact baseDefined.congr (by intro args; simp)
  exact seed.or image

theorem of_oneStep {x : V} {tag : Tag} (step : m.OneStep x tag) : m.holds x tag := by
  rcases step with ⟨seed, rfl⟩ | ⟨y, tagged, edge⟩
  · exact m.first seed
  · simpa only [Tag.next_previous] using m.next edge tagged

/-- Inversion of the least internal relation is itself an internal-set
argument; it does not replace membership by an externally finite derivation. -/
theorem inverse (model : SetModel E)
    (baseDefined : Definable E (fun _ : Fin 1 => 0) (fun args => base (args 0)))
    (edgeDefined : Definable E (fun _ : Fin 2 => 0) (fun args => edge (args 0) (args 1)))
    {x : V} {tag : Tag} (tagged : m.holds x tag) :
    (base x ∧ tag = .one) ∨ ∃ y previous, edge y x ∧ m.holds y previous ∧ tag = previous.next := by
  have oneStep := m.induction model m.OneStep (m.oneStep_definable model baseDefined edgeDefined)
    (fun _ hy => .inl ⟨hy, rfl⟩)
    (fun y _ _ relation prior _ => .inr ⟨y, by simpa only [Tag.previous_next] using prior, relation⟩)
    x tag tagged
  rcases oneStep with seed | ⟨y, previous, relation⟩
  · exact Or.inl seed
  · exact Or.inr ⟨y, tag.previous, relation, previous, (Tag.next_previous tag).symm⟩

end Model

/-- Construct the precise tagged cardinal relation from homogeneous formulas
for its base condition and exponential transition. -/
noncomputable def descentRelation (model : SetModel E) (o : Operations V)
    (baseDefined : Definable E (fun _ : Fin 1 => 0)
      (fun args => ¬o.below (args 0) o.bound))
    (edgeDefined : Definable E (fun _ : Fin 2 => 0)
      (fun args => ∃ y, o.same (args 1) (o.singleton y) ∧ args 0 = o.power y)) :
    Relation o (Admissible (E := E)) := by
  let m := construct model (base := fun a => ¬o.below a o.bound)
    (edge := fun q a => ∃ y, o.same a (o.singleton y) ∧ q = o.power y) baseDefined edgeDefined
  refine ⟨m.holds, m.first, ?_, ?_, ?_⟩
  · intro a y tag equal tagged
    exact m.next ⟨y, equal, rfl⟩ tagged
  · intro a tag tagged
    rcases m.inverse model baseDefined edgeDefined tagged with base | ⟨q, previous, ⟨y, equal, rfl⟩, tagged, equation⟩
    · exact Or.inl base
    · exact Or.inr ⟨y, previous, equal, tagged, equation⟩
  · intro P defined seed advance a tag tagged
    apply m.induction model P defined seed ?_ a tag tagged
    rintro q b previous ⟨y, equal, rfl⟩ tagged property
    exact advance b y previous equal tagged property

theorem descentRelation_defined (model : SetModel E) (o : Operations V)
    (baseDefined : Definable E (fun _ : Fin 1 => 0)
      (fun args => ¬o.below (args 0) o.bound))
    (edgeDefined : Definable E (fun _ : Fin 2 => 0)
      (fun args => ∃ y, o.same (args 1) (o.singleton y) ∧ args 0 = o.power y)) :
    Admissible (E := E) (descentRelation model o baseDefined edgeDefined).holds :=
  (construct model (base := fun a => ¬o.below a o.bound)
    (edge := fun q a => ∃ y, o.same a (o.singleton y) ∧ q = o.power y) baseDefined edgeDefined).holds_definable

end OpenTuring.Theory.NF.TaggedClosure
