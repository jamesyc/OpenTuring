module
import OpenTuring.Calculus.CGB2.Semantics.GateValidity

set_option warningAsError true in
assert_not_imported OpenTuring.SetTheory.GateModel.OfZF
  OpenTuring.SetTheory.Hulls.ScottHull OpenTuring.Calculus.CGB2.Semantics.ZF

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory OpenTuring.GateModel

example {V : Type*} [SetStructure V] [GateHull V] :
    OpenTuring.Calculus.CGB2.Semantics.GateValid (fun x y : V => x ∈ y) :=
  OpenTuring.Calculus.CGB2.Semantics.gateValid_of_gateHull
