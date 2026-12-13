module
import OpenTuring.Logic.Membership.Foundation.Semantics.FromSource
import OpenTuring.Logic.Membership.Foundation.Semantics.ToSource
import OpenTuring.Logic.Membership.Foundation.Syntax.Rewriting

open OpenTuring.Logic.Membership

set_option warningAsError true in
assert_not_imported OpenTuring.Theory.ZF.Axioms OpenTuring.Theory.ZF.FoundationModels
  OpenTuring.Calculus.CGB2.Certificates.Theory Foundation.FirstOrder.SetTheory.BST.BST

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory OpenTuring.Logic.Membership.Foundation
example {V : Type} [SetStructure V] (p : OpenTuring.Logic.Membership.Formula) (s : Nat → V) :
    Semiformula.Eval ![] s (ofSource 0 p) ↔
      OpenTuring.Logic.Membership.eval (fun x y : V => x ∈ y) p (certificateAssignment 0 ![] s) :=
  certificate_ofSource_eval p 0 ![] s
