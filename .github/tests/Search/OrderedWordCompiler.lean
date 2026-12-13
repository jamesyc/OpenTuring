module
import OpenTuring.Compiler.PrefixTree.WordCompiler

open OpenTuring.Compiler.Source.PrefixTree

private def markChoices (keys : List (Option Nat)) (branch : Option Nat → List Nat) : List Nat :=
  keys.flatMap fun key => (match key with | none => 0 | some n => n + 100) :: branch key

-- Terminal choices retain their first-occurrence position relative to other arms.
example : compileWords id markChoices [[], [2]] = [0, 102, 2] := rfl
example : compileWords id markChoices [[2], []] = [102, 2, 0] := rfl
-- A singleton is emitted directly, with no artificial selector or terminal marker.
example : compileWords id markChoices [[2, 3]] = [2, 3] := rfl
example : compileWords id markChoices ([] : List (List Nat)) = [] := rfl
-- Repeated terminal alternatives do not introduce duplicate choices.
example : compileWords id markChoices [[], [], [2]] = [0, 102, 2] := rfl

example (words : List (List Nat)) : ∀ word ∈ words, word.length < wordFuel words :=
  wordFuel_sufficient words

-- Terminal-only alternatives are compiled at every permitted depth.
example : compileWordsWithin id markChoices 1 [[], []] (by simp) = [0] := rfl
example : compileWordsWithin id markChoices 2 [[], []] (by simp) = [0] := rfl
example (fuel other : Nat) (words : List (List Nat))
    (first : ∀ word ∈ words, word.length < fuel)
    (second : ∀ word ∈ words, word.length < other) :
    compileWordsWithin id markChoices fuel words first =
      compileWordsWithin id markChoices other words second :=
  compileWordsWithin_fuel_independent id markChoices fuel other words first second
