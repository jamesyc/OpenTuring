module
public import OpenTuring.SetTheory.Forcing.OrderForcingFormulas
public import OpenTuring.SetTheory.Forcing.Language

open OpenTuring.Logic.Membership
@[expose] public section

namespace OpenTuring.SquareRepresentation.SetContextWithChoice

open OpenTuring.Calculus.RelationEquations

open OpenTuring.Logic.FirstOrder Expanded

variable {A : Type u} {V : Type v} {M : Algebra A} (N : SetContextWithChoice M V)

/-- The order-forcing model supplies a concrete instance of the generic semantics. -/
def forcingSemantics : OpenTuring.SetTheory.Forcing.Semantics V where
  mem := N.mem
  refines := N.Refines
  edge := N.OrderEdge

/-- A unary class defined with ground parameters and the empty extra predicate. -/
def GroundUnary (class_ : V → Prop) : Prop :=
  ∃ formula : Expanded.Formula V, Expanded.Bound formula 1 ∧
    ∀ env, Expanded.eval N.mem (fun _ _ => False) id formula env ↔ class_ (env 0)

abbrev Forces : Fragment V → V → (Nat → V) → Prop :=
  N.forcingSemantics.Forces

theorem force_refines (formula : Fragment V) {p q : V} (stronger : N.Refines q p) (env : Nat → V)
    (h : N.Forces formula p env) : N.Forces formula q env := by
  induction formula generalizing p q env with
  | bot | eq | mem => exact h
  | order => exact N.orderEdge_larger stronger h
  | and a b ia ib => exact ⟨ia stronger env h.1,ib stronger env h.2⟩
  | neg _ _ => exact fun r hr => h r (N.refines_trans hr stronger)
  | ex _ _ => exact fun r hr => h r (N.refines_trans hr stronger)

end OpenTuring.SquareRepresentation.SetContextWithChoice
