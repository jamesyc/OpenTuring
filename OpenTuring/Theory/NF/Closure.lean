module
public import OpenTuring.Theory.NF.Definability
public import OpenTuring.Theory.NF.Operations
public import OpenTuring.SetTheory.Membership.StratifiedFormulas.Closure

/-! Least internal closure for a homogeneously stratified relation. This is
constructed by NF comprehension, rather than assumed as an extra model field.
It also supplies set induction and the exact one-step decomposition. -/
@[expose] public section

namespace OpenTuring.Theory.NF
open OpenTuring.SetTheory.Membership

variable {V : Type u} {E R : V → V → Prop}

/-- NF constructs the least internal closed set for a homogeneous definable relation. -/
theorem SetModel.generated_exists (model : SetModel E)
    (relation : Definable E (fun _ : Fin 2 => 0) (fun args => R (args 0) (args 1)))
    (seed : V) : ∃ closure, Generated E R seed closure := by
  letI := model.nonempty
  exact (relation.generatedMembers seed).set_exists model

/-- The least closure has no members other than seeds and one-step images. -/
theorem SetModel.generated_oneStep (model : SetModel E)
    (relation : Definable E (fun _ : Fin 2 => 0) (fun args => R (args 0) (args 1)))
    {seed closure : V} (h : Generated E R seed closure) (y : V) :
    E y closure ↔ E y seed ∨ ∃ x, E x closure ∧ R x y := by
  have previous : Definable E (fun _ : Fin 2 => 0)
      (fun args => E (args 0) closure) := Definable.mem_parameter 0 closure
  have sameTypes : (fun _ : Fin 2 => (0 : Int)) = Fin.cases 0 (fun _ : Fin 1 => 0) := by
    funext i
    cases i using Fin.cases <;> rfl
  have body := previous.and relation
  rw [sameTypes] at body
  have image : Definable E (fun _ : Fin 1 => 0)
      (fun args => ∃ x, E x closure ∧ R x (args 0)) :=
    (Definable.ex 0 body).congr (fun _ => Iff.rfl)
  have seedMember : Definable E (fun _ : Fin 1 => 0)
      (fun args => E (args 0) seed) := Definable.mem_parameter 0 seed
  obtain ⟨oneStep, spec⟩ := (seedMember.or image).set_exists model
    (P := fun y => E y seed ∨ ∃ x, E x closure ∧ R x y)
  have included : Subset E oneStep closure := by
    intro z hz
    rcases (spec z).mp hz with base | ⟨x, hx, step⟩
    · exact h.includes z base
    · exact h.closed x z hx step
  have base : Subset E seed oneStep := fun z hz => (spec z).mpr (.inl hz)
  have closed : RelationClosed E R oneStep := fun x z hx step =>
    (spec z).mpr (.inr ⟨x, included x hx, step⟩)
  exact ⟨fun hy => (spec y).mp (h.least base closed y hy),
    fun hy => included y ((spec y).mpr hy)⟩

end OpenTuring.Theory.NF
