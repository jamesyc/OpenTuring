module
public import OpenTuring.SetTheory.Square.FoundationSyntax
public import OpenTuring.FirstOrder.MembershipFragment

/-! Transfer Foundation's finite definitions with set parameters into the
square context's existing admitted language. Only the finitely many
parameters occurring in the formula are named. -/
@[expose] public section
namespace OpenTuring.SquareRepresentation.SquareContext
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.Calculus.RelationEquations
open OpenTuring.FirstOrder.MembershipFragment
variable {A : Type u} {V : Type v} {M : Algebra A} (N : SquareContext M V)
variable [SetStructure V] [Nonempty V]

omit [SetStructure V] [Nonempty V] in
private theorem parameterEnv_ofFn {k : Nat} (params : Fin k → V) (x y : V) :
    (fun i : Fin (k+2) => parameterEnv (List.ofFn params) x y i.val) = attach ![x,y] params := by
  have atIndex (j : Fin (2+k)) :
      parameterEnv (List.ofFn params) x y j.val = Fin.append ![x,y] params j := by
    refine Fin.addCases ?_ ?_ j
    · intro i
      exact Fin.cases rfl (fun i => Fin.cases rfl (fun j => Fin.elim0 j) i) i
    · intro i
      rw [Fin.append_right]
      simp [parameterEnv,OpenTuring.Logic.Membership.pushValue,
        show 2 + i.val = i.val + 1 + 1 by omega]
  funext i
  exact atIndex (Fin.cast (Nat.add_comm k 2) i)

theorem foundation_definition (membership : ∀x y : V, N.mem x y ↔ x ∈ y)
    (p : SetTheorySemiformula V 2) :
    BinaryFormula N.square (fun x y => p.Eval ![x,y] id) := by
  obtain ⟨k,body,params,meaning⟩ := with_parameters p
  have described := N.foundation_formula_of_membership membership (toFormula body)
  obtain ⟨formula,bound,reading⟩ := described
  refine ⟨List.ofFn params,formula,?_,?_⟩
  · simpa only [List.length_ofFn] using bound
  · intro x y
    apply (reading (parameterEnv (List.ofFn params) x y)).trans
    apply (toFormula_eval body _).trans
    rw [parameterEnv_ofFn]
    exact meaning ![x,y]

theorem foundation_relation (membership : ∀x y : V, N.mem x y ↔ x ∈ y)
    {r : V → V → Prop} (defined : ℒₛₑₜ-relation[V] r) : BinaryFormula N.square r := by
  obtain ⟨p,specification⟩ := defined.definable
  obtain ⟨params,formula,bound,reading⟩ := N.foundation_definition membership p
  exact ⟨params,formula,bound,fun x y => (reading x y).trans (specification.iff ![x,y])⟩

end OpenTuring.SquareRepresentation.SquareContext
