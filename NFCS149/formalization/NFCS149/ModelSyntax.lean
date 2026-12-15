module

public import NFCS149.Calculus
public import OpenTuring.Search.Arithmetic.ModelCounterExpressions
public import OpenTuring.Calculus.BinaryImplication.Model

/-! Arithmetic interpretations of the seven numerical expressions.
This layer contains no register program, tape, or execution certificates.
-/

@[expose] public section
namespace NFCS149.ModelSyntax

open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.FirstOrder OpenTuring.Arithmetic.Model
open OpenTuring.Search.CounterExpressions
open OpenTuring.Calculus.BinaryImplication.Model

variable {A : Type} [L_arith.Structure A]

def inputs (rank parameter cache : A) : Fin 3 → A := ![rank, parameter, cache]

noncomputable def value (row : Calculus.Row) (rank parameter cache : A) : A :=
  (Calculus.expression row).evalModel (inputs rank parameter cache)

variable (hPA : A ⊨ PA)
include hPA

theorem value_defined (row : Calculus.Row) {n : Nat}
    {rank parameter cache : (Fin n → A) → A}
    (dr : FiniteDefinableFunction L_arith A rank)
    (dp : FiniteDefinableFunction L_arith A parameter)
    (dc : FiniteDefinableFunction L_arith A cache) :
    FiniteDefinableFunction L_arith A
      (fun xs => value row (rank xs) (parameter xs) (cache xs)) := by
  refine CounterExpr.evalModel_defined hPA (Calculus.expression row)
    (fun xs => inputs (rank xs) (parameter xs) (cache xs)) ?_
  exact Fin.cases dr (Fin.cases dp (Fin.cases dc (fun i => i.elim0)))

theorem eval_successorExpr (env : Fin 3 → A) (x : Calculus.Expr) :
    (Calculus.successorExpr x).evalModel env = succA A (x.evalModel env) := by
  change addA A (x.evalModel env) (succA A (zeroA A)) = _
  rw [(basicLaws_of_model hPA).add_succ, (basicLaws_of_model hPA).add_zero]

theorem eval_atomExpr (env : Fin 3 → A) (x y : Calculus.Expr) :
    (Calculus.atomExpr x y).evalModel env = atom (x.evalModel env) (y.evalModel env) := by
  change addA A (mulA A (succA A (succA A (zeroA A)))
    (pairC A (y.evalModel env) (x.evalModel env))) (zeroA A) = _
  rw [(basicLaws_of_model hPA).add_zero, pa_succ_mul hPA, pa_succ_mul hPA,
    pa_zero_mul hPA, pa_zero_add hPA]
  rfl

theorem eval_impExpr (env : Fin 3 → A) (x y : Calculus.Expr) :
    (Calculus.impExpr x y).evalModel env = imp (x.evalModel env) (y.evalModel env) := by
  rw [Calculus.impExpr, eval_successorExpr hPA, eval_atomExpr hPA]
  rfl

end NFCS149.ModelSyntax
