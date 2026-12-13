module

public import Foundation.FirstOrder.Syntax.Classical.Operator

@[expose] public section

namespace OpenTuring.Arithmetic.Interpretation

open FFL FFL.FirstOrder

/-- Marker-relative templates indexed by the arities of a source signature.
Function templates take the marker, the arguments, and then the output. -/
structure RelationalTemplates (Source Target : Language) where
  marker : Semisentence Target 1
  domain : Semisentence Target 2
  equality : Semisentence Target 3
  relation {k : ℕ} : Source.Rel k → Semisentence Target (k + 1)
  function {k : ℕ} : Source.Func k → Semisentence Target (k + 2)

/-- Target-language templates for arithmetic. -/
structure Interp (Target : Language) where
  mark : Semisentence Target 1
  dom : Semisentence Target 2
  eq : Semisentence Target 3
  lt : Semisentence Target 3
  zero : Semisentence Target 2
  one : Semisentence Target 2
  add : Semisentence Target 4
  mul : Semisentence Target 4

/-- The familiar arithmetic templates specialize the arity-indexed signature interface. -/
def Interp.toRelationalTemplates {Target : Language} (ι : Interp Target) :
    RelationalTemplates ℒₒᵣ Target where
  marker := ι.mark
  domain := ι.dom
  equality := ι.eq
  relation
    | .eq => ι.eq
    | .lt => ι.lt
  function
    | .zero => ι.zero
    | .one => ι.one
    | .add => ι.add
    | .mul => ι.mul

end OpenTuring.Arithmetic.Interpretation
