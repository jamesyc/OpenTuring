module
public import OpenTuring.SetTheory.Classes.TransitiveClassDefinitions
public import OpenTuring.SetTheory.Classes.RecurrenceCapabilities
public import OpenTuring.SetTheory.Square.FoundationDefinitions

/-! Represent a definable family of inner-model set bounds in an ambient
class universe. The represented relation has an actual set-sized section
at every ambient point, including points outside the inner model. -/
@[expose] public section
namespace OpenTuring.SquareRepresentation.SquareContext
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.Calculus.RelationEquations
open OpenTuring.SetTheory.Classes

variable {A : Type u} {V : Type} {M : Algebra A} (N : SquareContext M V)
variable [SetStructure V] [Nonempty V]
variable {P : V → Prop} [TransitiveClass P] [Nonempty (Subtype P)]

theorem transitiveClass_boundedRelation
    (membership : ∀ x y : V, N.mem x y ↔ x ∈ y) (closed : N.ClassComprehension)
    (bound : Subtype P → Subtype P) (boundDefined : ℒₛₑₜ-function₁[Subtype P] bound) :
    ∃ relation : A,
      (∀ x y : Subtype P, N.square.rel relation x.val y.val ↔ y ∈ bound x) ∧
      (∀ x y, N.square.rel relation x y → P x ∧ P y) ∧
      (∀ x, ∃ set, ∀ y, N.square.rel relation x y → N.mem y set) := by
  have innerDefined : ℒₛₑₜ-relation[Subtype P] (fun x y => y ∈ bound x) := by
    let _ := boundDefined
    definability
  obtain ⟨ambient,defined,guards,innerReading⟩ := TransitiveClass.ambient_relation innerDefined
  obtain ⟨relation,reading⟩ := closed ambient (N.foundation_relation membership defined)
  refine ⟨relation,fun x y => (reading x.val y.val).trans (innerReading x y),
    fun x y present => guards x y ((reading x y).mp present),?_⟩
  intro x
  classical
  by_cases belongs : P x
  · let point : Subtype P := ⟨x,belongs⟩
    refine ⟨(bound point).val,?_⟩
    intro y present
    have ambientPresent := (reading x y).mp present
    let member : Subtype P := ⟨y,(guards x y ambientPresent).2⟩
    exact (membership y (bound point).val).mpr ((innerReading point member).mp ambientPresent)
  · refine ⟨N.empty,?_⟩
    intro y present
    exact (belongs (guards x y ((reading x y).mp present)).1).elim

end OpenTuring.SquareRepresentation.SquareContext
