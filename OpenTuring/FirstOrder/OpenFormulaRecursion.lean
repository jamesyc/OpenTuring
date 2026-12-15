module
public import Foundation.FirstOrder.Syntax.Classical.Formula
public import Lean.Elab.Tactic.Omega

/-! Induction on open formulas without changing their fixed bound-variable
arity. This is useful for finite matrix readers whose output signature is
chosen for one fixed tuple of source arguments. -/
@[expose] public section
namespace OpenTuring.FirstOrder
open FFL FFL.FirstOrder

theorem openFormula_induction {L : Language} {ξ : Type*} {n : Nat}
    {P : Semiformula L ξ n → Prop}
    (verum : P ⊤) (falsum : P ⊥)
    (rel : ∀ {k} (symbol : L.Rel k) (terms : Fin k → Semiterm L ξ n), P (.rel symbol terms))
    (nrel : ∀ {k} (symbol : L.Rel k) (terms : Fin k → Semiterm L ξ n), P (.nrel symbol terms))
    (conjunction : ∀ p q, p.Open → q.Open → P p → P q → P (p ⋏ q))
    (disjunction : ∀ p q, p.Open → q.Open → P p → P q → P (p ⋎ q))
    (formula : Semiformula L ξ n) (openFormula : formula.Open) : P formula :=
  match formula, openFormula with
  | .verum, _ => verum
  | .falsum, _ => falsum
  | .rel symbol terms, _ => rel symbol terms
  | .nrel symbol terms, _ => nrel symbol terms
  | .and first second, opened =>
    conjunction first second (Semiformula.open_and.mp opened).1 (Semiformula.open_and.mp opened).2
      (openFormula_induction verum falsum rel nrel conjunction disjunction first
        (Semiformula.open_and.mp opened).1)
      (openFormula_induction verum falsum rel nrel conjunction disjunction second
        (Semiformula.open_and.mp opened).2)
  | .or first second, opened =>
    disjunction first second (Semiformula.open_or.mp opened).1 (Semiformula.open_or.mp opened).2
      (openFormula_induction verum falsum rel nrel conjunction disjunction first
        (Semiformula.open_or.mp opened).1)
      (openFormula_induction verum falsum rel nrel conjunction disjunction second
        (Semiformula.open_or.mp opened).2)
  | .all _, opened => (Semiformula.not_open_all opened).elim
  | .exs _, opened => (Semiformula.not_open_exs opened).elim
termination_by formula.complexity
decreasing_by all_goals (simp_all [Semiformula.complexity]; omega)

end OpenTuring.FirstOrder
