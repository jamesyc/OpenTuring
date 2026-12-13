module
import OpenTuring.Rewriting.Encoded

set_option warningAsError true in
assert_not_imported OpenTuring.Calculus.RelationEquations OpenTuring.Calculus.RelationEquations.Guarded.Signature OpenTuring.Search.Scheduler

open OpenTuring.Rewriting OpenTuring.Encoding.Words.Cantor in
example (t : RawTerm) :
    readTreePrefix (encodeTokens t.tokens 1) = some (t, 1) ∧
      decodeTree (encodeTokens t.tokens 1) = none ∧ decodeTree t.encode = some t := by
  have parsed :=  readTreePrefix_complete t 1
  refine ⟨parsed, ?_, decodeTree_eq_some_iff.mpr rfl⟩
  change readTreePrefix _ = _ at parsed
  simp [decodeTree, parsed]
