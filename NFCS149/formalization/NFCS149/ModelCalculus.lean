module

public import NFCS149.ModelPostfix
public import NFCS149.ModelCompare

/-! Arithmetic properties of the exact source rows in arbitrary PA models. -/

@[expose] public section
namespace NFCS149.ModelCalculus

open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.Arithmetic.Model OpenTuring.Search.CounterExpressions
open OpenTuring.Calculus.BinaryImplication.Model
open NFCS149.ModelPostfix (value inputs eval_atomExpr eval_successorExpr)

variable {A : Type} [L_arith.Structure A]

noncomputable def header (x : A) : A := imp (zeroA A) x
noncomputable def csDiagonal (a : A) : A := imp a a
noncomputable def csFirst (a : A) : A := header (atom a (atom (csDiagonal a) (zeroA A)))
noncomputable def csSecond (a : A) : A :=
  header (atom a (atom (atom (atom a (csFirst a)) a) (zeroA A)))
noncomputable def csLeft (a c : A) : A := atom (atom (csFirst a) (atom a (csSecond a))) (atom a c)
noncomputable def csRight (a c : A) : A := atom (csDiagonal a) (header c)

variable (hPA : A ⊨ PA)
include hPA

theorem eval_impExpr (env : Fin 3 → A) (x y : Calculus.Expr) :
    (Calculus.impExpr x y).evalModel env = imp (x.evalModel env) (y.evalModel env) := by
  rw [Calculus.impExpr, eval_successorExpr hPA, eval_atomExpr hPA]
  rfl

theorem eval_headerExpr (env : Fin 3 → A) (x : Calculus.Expr) :
    (Calculus.headerExpr x).evalModel env = header (x.evalModel env) := by
  rw [Calculus.headerExpr, eval_impExpr hPA]
  rfl

theorem value_cantorian (rank parameter cache : A) :
    value .cantorian rank parameter cache = atom (csLeft rank cache) (csRight rank cache) := by
  simp only [value, Calculus.expression, Calculus.csDiagonalExpr, Calculus.csFirstExpr,
    Calculus.csSecondExpr, eval_atomExpr hPA, eval_impExpr hPA, eval_headerExpr hPA,
    Calculus.rankExpr, Calculus.cacheExpr, Calculus.zeroExpr, CounterExpr.evalModel,
    inputs, Matrix.cons_val_zero, Matrix.cons_val_two,
    pa_ofNat_zero, csLeft, csRight, csDiagonal, csFirst, csSecond]
  rfl

theorem cantorian_above_cache (rank parameter cache : A) :
    ltA A cache (value .cantorian rank parameter cache) := by
  rw [value_cantorian hPA]
  exact pa_lt_of_lt_of_le hPA (imp_right_lt hPA (zeroA A) cache)
    (pa_le_trans hPA (atom_right_le hPA (csDiagonal rank) (header cache))
      (atom_right_le hPA (csLeft rank cache) (csRight rank cache)))

/-- The unretained rank-zero row never passes the automatic MODE comparison. -/
theorem last_row_comparison_misses (parameter cache : A) :
    cache ≠ ModelCompare.implication (value .cantorian (zeroA A) parameter cache) parameter := by
  intro equal
  have below := pa_lt_trans hPA (cantorian_above_cache hPA (zeroA A) parameter cache)
    (imp_left_lt hPA (value .cantorian (zeroA A) parameter cache) parameter)
  exact ((pa_lt_iff_le_and_ne hPA).mp below).2 equal

end NFCS149.ModelCalculus
