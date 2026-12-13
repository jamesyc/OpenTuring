module
import OpenTuring.Calculus.RelationEquations.Guarded.Dictionary

set_option warningAsError true in
assert_not_imported OpenTuring.Theory.I3.GuardedConsistency

open OpenTuring.Rewriting OpenTuring.Equational OpenTuring.Calculus.RelationEquations.Guarded
open OpenTuring.Calculus.RelationEquations.Guarded.Templates (Guarded)

private structure Entry where
  left : RawTerm
  middle : RawTerm
  right : RawTerm
  fourth : {term : RawTerm // Guarded term}

private def fields (w : Entry) : Fin 4 → RawTerm :=
  NativeAlgebra.valuation w.left w.middle w.right w.fourth.val

-- The two coverage witnesses can choose different entries.
example (seed : {term : RawTerm // Guarded term}) (s t : RawTerm) :
    Dictionary.Proves fields s t ↔ Derives s t := by
  apply Dictionary.proves_iff_derives
  constructor
  · intro a b c
    exact ⟨⟨a, b, c, seed⟩, rfl, rfl, rfl⟩
  · intro d safe
    exact ⟨⟨d, d, d, ⟨d, safe⟩⟩, rfl⟩
  · exact fun w => w.fourth.property
