module
public import OpenTuring.Calculus.RelationEquations.RecoveredInfinity
public import OpenTuring.Theory.ZF.Axioms

/-! Assemble the named ZFC axioms from the recovered square model.
Generic active-set and rank results do not import this adapter. -/
open OpenTuring.Logic.Membership
@[expose] public section

namespace OpenTuring.SquareRepresentation.NamedModel

open OpenTuring.Calculus.RelationEquations

open OpenTuring.Logic.FirstOrder SetContextWithChoice

variable {A : Type u} {V : Type v} {M : Algebra A} (N : NamedModel M V)

theorem recovered_zfc (p : Formula) (h : OpenTuring.Theory.ZF.Axiom p ∨ p = choiceAxiom) (env : Nat → V) :
    eval N.mem p env := by
  have basic (h : SquareRepresentation.BaseAxiom p) :=
    N.square.base_axioms N.projections N.laws N.names N.operations.pairs p h env
  rcases h with axiom_ | choice
  · rcases axiom_ with fixed | separation | replacement
    · rcases fixed with h | h | h | h | h | h | h | h | h | h | h
      all_goals subst p
      all_goals first
        | exact N.fixed_omega env
        | exact N.fixed_foundation env
        | exact basic (by simp [SquareRepresentation.BaseAxiom])
    · obtain ⟨n, body, bound, rfl⟩ := separation
      exact separation_schema N.projections N.laws N.names body n bound env
    · obtain ⟨n, body, bound, rfl⟩ := replacement
      exact replacement_schema N.projections N.laws N.names body n bound env
  · exact basic (by simp [SquareRepresentation.BaseAxiom, choice])

end OpenTuring.SquareRepresentation.NamedModel
