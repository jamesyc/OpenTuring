module
public import OpenTuring.SetTheory.SetModel
public import OpenTuring.Logic.Membership.Foundation.Semantics.Scoped

/-! Reuse the existing Foundation syntax backend inside a square context.
Only the membership structure and finite formula translation enter here;
Foundation's set-theory axioms are a separate requirement of later clients. -/
@[expose] public section
namespace OpenTuring.SquareRepresentation.SquareContext
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.Calculus.RelationEquations
open OpenTuring.Logic.Membership
variable {A : Type u} {V : Type v} {M : Algebra A} (N : SquareContext M V)

@[instance_reducible] def foundationStructure : SetStructure V := ⟨fun y x => N.mem x y⟩

theorem foundation_formula_of_membership [SetStructure V] [Nonempty V]
    (membership : ∀x y : V, N.mem x y ↔ x ∈ y) {n : Nat} (p : SetTheorySemisentence n) :
    N.square.Definable n (fun env => p.Evalb (fun i => env i.val)) := by
  let formula := Foundation.fromFoundation p
  have same : N.mem = (fun x y : V => x ∈ y) :=
    funext fun x => funext fun y => propext (membership x y)
  apply Definable.lift_set_formula formula.formula formula.bound
  intro env
  change eval N.mem formula.formula env ↔ _
  rw [same]
  exact (formula.eval_iff_eval (fun x y : V => x ∈ y) (fun i => env i.val)
    env (fun _ => rfl)).symm.trans (Foundation.fromFoundation_eval p (fun i => env i.val))

theorem foundation_formula {n : Nat} (p : SetTheorySemisentence n) :
    letI := N.foundationStructure
    N.square.Definable n (fun env => p.Evalb (fun i => env i.val)) := by
  let := N.foundationStructure
  let : Nonempty V := ⟨N.empty⟩
  exact N.foundation_formula_of_membership (fun _ _ => Iff.rfl) p

end OpenTuring.SquareRepresentation.SquareContext
