module
import OpenTuring.SetTheory.Cantorian.Extension

/-! Cantorian concepts and the CS sentence without selecting a base set theory. -/
set_option warningAsError true

assert_not_imported OpenTuring.Theory.NF.Axioms OpenTuring.Theory.NF.Semantics
assert_not_imported OpenTuring.Theory.ZF.Axioms OpenTuring.SetTheory.Membership.Cardinal
assert_not_imported Foundation.FirstOrder.Arithmetic.Basic

open OpenTuring.Logic.Membership
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Membership
open OpenTuring.SetTheory.Cantorian

example : Closed axiomSentence.formula := axiomSentence.bound

example {V : Type u} (E : V → V → Prop) (s : Nat → V) :
    eval E axiomSentence.formula s ↔ ∀ a, IsCantorian E a → IsStronglyCantorian E a :=
  eval_axiomSentence s

example {V : Type u} (base : Theory) (E : V → V → Prop) (inhabited : Nonempty V) :
    Theory.AssignmentValid (withAxiom base) E ↔ Theory.AssignmentValid base E ∧ Axiom E :=
  assignmentValid_withAxiom_iff base E inhabited

example {V : Type u} {E : V → V → Prop} (pairs : Pairing E)
    {a graph x y : V} (spec : SingletonGraph E a graph) :
    At E graph x y ↔ E x a ∧ Pair E x x y := spec.value pairs

example {V : Type u} {E : V → V → Prop} (pairs : Pairing E)
    {source target graph inverse : V} (h : Bijection E source target graph)
    (reversal : InverseGraph E graph inverse) : Bijection E target source inverse :=
  h.inverse pairs reversal

example (base : Theory) (h : Theory.Consistent (withAxiom base)) : Theory.Consistent base :=
  base_consistent h

#print axioms OpenTuring.SetTheory.Membership.Bijection.inverse
#print axioms OpenTuring.SetTheory.Cantorian.SingletonGraph.value
#print axioms OpenTuring.SetTheory.Cantorian.eval_axiomSentence
#print axioms OpenTuring.SetTheory.Cantorian.assignmentValid_withAxiom_iff
