module
import OpenTuring.Theory.I3.ZFC

open OpenTuring.Logic.Membership
open OpenTuring.Theory.ZF

set_option warningAsError true in
assert_not_imported OpenTuring.Theory.I3.ZF OpenTuring.Theory.I3.NamedModels OpenTuring.Theory.I3.Model
  OpenTuring.SetTheory.Axioms.Semantics OpenTuring.SetTheory.Square.FromClassModel

open OpenTuring.Logic.Membership (Formula choiceAxiom)
open OpenTuring.Theory.I3

example (p : Formula) :
    ZFCI3Axiom p = (OpenTuring.Theory.ZF.Axiom p ∨ p = choiceAxiom ∨ p = i3Axiom) := by
  simp only [ZFCI3Axiom, Membership.withI3, OpenTuring.Logic.AxiomSet.adjoin, OpenTuring.Logic.AxiomSet.extend, or_assoc]

example : OpenTuring.Theory.I3.ZFCI3Axiom = ZFCI3Axiom := rfl
