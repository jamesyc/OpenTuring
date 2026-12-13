module
public import Foundation.FirstOrder.Syntax.Classical.Operator

namespace OpenTuring.OwnershipFixtures.Dependency

open FFL.FirstOrder

/-- Referencing this equation can make Lean write the dependency's helper in our olean. -/
public theorem fn_equation {L : Language} {k} (f : L.Func k) :
    Semiterm.fn f = ⟨Semiterm.func f (#·)⟩ := by
  rw [Semiterm.fn]

end OpenTuring.OwnershipFixtures.Dependency
