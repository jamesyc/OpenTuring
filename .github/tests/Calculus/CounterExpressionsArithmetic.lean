module
import OpenTuring.Calculus.TaggedExpressions
import OpenTuring.Calculus.TaggedExpressions.Arithmetic

open OpenTuring.Search.CounterExpressions
open OpenTuring.Calculus.TaggedExpressions
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

-- The syntax works with no inputs and with more than the old nine slots.
private def closed : CounterExpr 0 := .tagged 7 5 (.number 2) (.number 3)
private def wide : CounterExpr 17 := .add (.scaled 11 (.input 16)) (.number 4)

example : closed.closed = true := rfl
example : wide.eval (fun i => i.val) = 180 := rfl
example : (expressionCodes (inputs := 17) 7).bot = .number 1 := rfl

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

example (v : Fin 18 → V) : wide.graph.val.Evalb v ↔ v 0 = wide.modelEval (v ·.succ) :=
  wide.graph_eval v

example (s : Fin 0 → V) : closed.modelEval s = (closed.eval Fin.elim0 : V) := by
  simpa only [show (fun _ : Fin 0 => 0) = Fin.elim0 from Subsingleton.elim _ _] using
    closed.eval_closed rfl s
