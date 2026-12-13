module
import OpenTuring.Store.FiniteList

open OpenTuring.Store

example : ofList (count := 12) 0 ([] : List Nat) 0 = 0 := by decide
example : ofList (count := 12) 0 [5] 0 = 5 ∧ ofList (count := 12) 0 [5] 1 = 0 ∧ ofList (count := 12) 0 [5] 11 = 0 := by decide
example : ofList (count := 12) 0 (List.range' 1 11) 10 = 1 ∧ ofList (count := 12) 0 (List.range' 1 11) 11 = 0 := by decide
example : ofList (count := 12) 0 (List.range' 1 12) 0 = 12 ∧ ofList (count := 12) 0 (List.range' 1 12) 11 = 1 := by decide

-- List-backed stores do not require numerals or arithmetic on values.
example : ofList (count := 2) "missing" ["present"] 1 = "missing" := rfl
