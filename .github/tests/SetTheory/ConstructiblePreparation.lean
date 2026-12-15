module
import OpenTuring.SetTheory.Classes.ConstructiblePreparation

set_option warningAsError true
assert_not_imported OpenTuring.Theory.NF.Semantics OpenTuring.Theory.NFU.Semantics
assert_not_imported OpenTuring.SetTheory.Cantorian.Sentence

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SquareRepresentation OpenTuring.Calculus.RelationEquations
open OpenTuring.SetTheory.Classes
variable {A : Type u} {V : Type} {M : Algebra A} (N : SquareContext M V)
variable [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

example (membership : ∀x y : V, N.mem x y ↔ x ∈ y) (closed : N.ClassComprehension) :
    ∃host before, (∀x, N.square.rel host x x ↔ RelativeConstructible (∅ : V) x) ∧
      N.OrdinalClosedClass host ∧ N.ClassWellOrder host before :=
  N.constructible_preparation_host membership closed
