module
import OpenTuring.Theory.I0.Axiom

open FFL.FirstOrder FFL.FirstOrder.SetTheory

set_option warningAsError true in
assert_not_imported OpenTuring.Theory.I0.ZF OpenTuring.Theory.I0.ZFC OpenTuring.Theory.I3.NamedModels
  Foundation.FirstOrder.SetTheory.ZF.Basic Foundation.FirstOrder.SetTheory.ZF.Model
  Foundation.FirstOrder.SetTheory.ZF.ZF OpenTuring.SetTheory.Recursion.UnionHierarchy

example : SetTheorySentence := OpenTuring.Theory.I0.properUltrapowerSentence

-- The generalized constructor preserves the original constructible-step syntax.
open OpenTuring.SetTheory.Classes in
example : relativeConstructibleBlueprint.graph =
    “result history base. ∃ length pred,
      !lh.dfn length history ∧ !sUnion.dfn pred length ∧
        ((!isEmpty length ∧ result = base) ∨
         (¬!isEmpty length ∧ !succ.dfn length pred ∧
          ∃ prior, !znth.dfn prior history pred ∧ !definableSubsetsDef result prior) ∨
         (¬!isEmpty length ∧ ¬!succ.dfn length pred ∧
          ∃ values, !range.dfn values history ∧ !sUnion.dfn result values))” := rfl
