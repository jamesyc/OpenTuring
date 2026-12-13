module
import OpenTuring.Calculus.TaggedExpressions

open OpenTuring.Search.CounterExpressions

-- This consumer is built from the package with no external dependencies.
private def closed : CounterExpr 0 := .tagged 7 5 (.number 2) (.number 3)
private def wide : CounterExpr 17 := .add (.scaled 11 (.input 16)) (.number 4)

example : closed.closed = true := rfl
example : wide.eval (fun i => i.val) = 180 := rfl
example : closed.eval Fin.elim0 = taggedNat 7 5 2 3 := rfl

set_option warningAsError true in
assert_not_imported Foundation.FirstOrder.Arithmetic.Basic OpenTuring.Calculus.SevenHead.Generic.Logic

example : (OpenTuring.Calculus.TaggedExpressions.expressionCodes (inputs := 17) 7).bot = .number 1 := rfl
