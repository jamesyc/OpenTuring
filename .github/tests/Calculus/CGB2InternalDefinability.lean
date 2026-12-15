module
import OpenTuring.Calculus.CGB2.BeforeAX.Internal.Definability

set_option warningAsError true in
assert_not_imported OpenTuring.Calculus.CGB2.BeforeAX.Internal.Compiler
  OpenTuring.Calculus.CGB2.BeforeAX.Internal.Scheduler

open _root_.FirstOrder _root_.FirstOrder.Language OpenTuring.Arithmetic.Model
open OpenTuring.FirstOrder
open OpenTuring.Calculus.CGB2 OpenTuring.Calculus.CGB2.BeforeAX OpenTuring.Calculus.CGB2.BeforeAX.Internal

universe u
example {A : Type u} [L_arith.Structure A] (hPA : A ⊨ PA)
    (E : AxiomPrefix A) {n : Nat} {memory : (Fin n → A) → A}
    (defined : FiniteDefinableFunction L_arith A memory) :
    FiniteDefinableFunction L_arith A (fun args =>
      encodeMemory A ((prepare (arithmeticOperations A)) E (decodeMemory A (memory args)))) :=
  prepend_defined hPA E defined

-- The existing constant-prefix API still exposes the raw pairC fold.
example {A : Type u} [L_arith.Structure A] (hPA : A ⊨ PA)
    (E : AxiomPrefix A) {n : Nat} {memory : (Fin n → A) → A}
    (defined : FiniteDefinableFunction L_arith A memory) :
    FiniteDefinableFunction L_arith A (fun args => E.entries.foldr (pairC A) (memory args)) :=
  stack_defined hPA E.entries defined
