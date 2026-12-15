module
import OpenTuring.Arithmetic.Interpretation.OrdinarySyntax

open FFL FFL.FirstOrder OpenTuring.Arithmetic.Interpretation

variable {T : Language} (ι : Interp T) {ξ : Type*} {k n : ℕ}

example (φ : Semisentence T k) (w : Fin k → Semiterm T ξ n) :
    Semiformula T ξ n := tplFor φ w

-- Reindexing can also be bound before elaboration has an expected result type.
example (d : ℕ) (i : Fin (n + d)) :
    Fin (n + 1) → Semiterm T ℕ (n + d) := by
  let reindex := pushVFor (Target := T) (ξ := ℕ) d i
  exact reindex

example (d : ℕ) (i : Fin (n + d)) :
    Fin (n + 1) → Semiterm T Empty (n + d) := pushVFor d i

example (ε : Semiterm T ℕ n) (t : Semiterm ℒₒᵣ ℕ n) :
    Semiformula T ℕ (n + 1) := GxFor ι ε t

example (ε : Semiterm T Empty n) (t : Semiterm ℒₒᵣ Empty n) :
    Semisentence T (n + 1) := GxFor ι ε t
