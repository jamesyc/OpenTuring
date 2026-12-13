module
public import OpenTuring.SetTheory.Recursion.FoundationSyntax

/-! Syntax for a hierarchy with a supplied successor operation and union at limits.
The seed is a parameter of the recursion. The successor graph orders its
arguments as output, then input. -/
@[expose] public section

namespace OpenTuring.SetTheory.Recursion.UnionHierarchy

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

/-- Read the empty, successor and limit cases from the history's length. -/
def stepDef (nextDef : SetTheorySemisentence 2) : SetTheorySemisentence 3 :=
  “result history base. ∃ length pred,
    !lh.dfn length history ∧ !sUnion.dfn pred length ∧
      ((!isEmpty length ∧ result = base) ∨
       (¬!isEmpty length ∧ !succ.dfn length pred ∧
        ∃ prior, !znth.dfn prior history pred ∧ !nextDef result prior) ∨
       (¬!isEmpty length ∧ ¬!succ.dfn length pred ∧
        ∃ values, !range.dfn values history ∧ !sUnion.dfn result values))”

/-- One seed parameter; the successor operation is supplied by its graph. -/
def blueprint (nextDef : SetTheorySemisentence 2) : RecursionBlueprint 1 where
  graph := stepDef nextDef

end OpenTuring.SetTheory.Recursion.UnionHierarchy
