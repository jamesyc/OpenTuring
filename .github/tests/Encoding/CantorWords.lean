module
import OpenTuring.Encoding.Words.Cantor

set_option warningAsError true in
assert_not_imported OpenTuring.Rewriting OpenTuring.Search.Scheduler OpenTuring.Calculus.RelationEquations

-- Four tokens exercise the representation boundary without evaluating a long proof word.
example : (OpenTuring.Encoding.Words.Cantor.encodeTokens (List.replicate 4 ⟨0, 0⟩) 0).log2 + 1 = 38 := by
  decide

-- Prove the result structurally even when the corresponding numeral is impractical to expand.
open OpenTuring.Encoding.Words.Cantor in
example (n : Nat) : matchTokens (List.replicate n ⟨0, 0⟩)
    (encodeTokens (List.replicate n ⟨0, 0⟩) 17) = some 17 :=
  matchTokens_encoded _ _
