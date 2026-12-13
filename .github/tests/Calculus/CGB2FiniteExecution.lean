module
import OpenTuring.Calculus.CGB2.FiniteExecution

set_option warningAsError true in
assert_not_imported OpenTuring.Calculus.CGB2.Native OpenTuring.Arithmetic.Model.PA.Coding
  OpenTuring.Calculus.CGB2.BeforeAX.Core

open OpenTuring.Calculus.CGB2
universe u

example {Value : Type u} (ops : Operations Value) (axioms : AxiomPrefix Value) (m : Memory Value) :
    runCommands ops axioms [] m = some m := rfl

example {Value : Type u} {ops : Operations Value} {axioms : AxiomPrefix Value}
    {a b : List (Command Value)} {x y z : Memory Value}
    (first : RunsToOrHalts ops axioms a x y) (second : RunsToOrHalts ops axioms b y z) :
    RunsToOrHalts ops axioms (a ++ b) x z := first.append second
