module
import OTAxiomCheck
import OpenTuring.SetTheory.Graphs.Conjugation
import OpenTuring.SetTheory.Actions.Agreement

set_option warningAsError true
assert_not_imported OpenTuring.SetTheory.Supported.PartialIsomorphisms
  OpenTuring.Theory.NF.Axioms OpenTuring.Theory.NFU.Semantics OpenTuring.Machine.PartialRun

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

example {embedding graph source target liftedSource liftedTarget : V}
    (injective : Injective embedding) (one : (⟨source,liftedSource⟩ₖ : V) ∈ embedding)
    (two : (⟨target,liftedTarget⟩ₖ : V) ∈ embedding) :
    (⟨liftedSource,liftedTarget⟩ₖ : V) ∈ relationConjugate embedding graph ↔
      (⟨source,target⟩ₖ : V) ∈ graph := relationConjugate_reads injective one two

example {embedding graph : V} (function : IsFunction embedding)
    (injective : Injective embedding) (original : IsFunction graph) :
    IsFunction (relationConjugate embedding graph) :=
  relationConjugate_function function injective original

example {carrier family points first second object : V} {domain : V → Prop} {act : V → V → V}
    (action : GroupAction carrier family domain act) (group : PermutationFamily carrier family)
    (typed : domain object) (support : Supports family (fun graph => act graph object = object) points)
    (included : points ⊆ carrier) (one : first ∈ family) (two : second ∈ family)
    (agree : ∀ point ∈ points, ∀ target, (⟨point,target⟩ₖ : V) ∈ first →
      (⟨point,target⟩ₖ : V) ∈ second) : act first object = act second object :=
  action.eq_of_agree_on_support group typed support included one two agree

run_cmd OTAxiomCheck.check .exact OTAxiomCheck.standard [
  `OpenTuring.SetTheory.Graphs.relationConjugate_defines,
  `OpenTuring.SetTheory.Graphs.relationConjugate_reads,
  `OpenTuring.SetTheory.Graphs.relationConjugate_function,
  `OpenTuring.SetTheory.Graphs.relationConjugate_injective,
  `OpenTuring.SetTheory.Graphs.relationConjugate_domain,
  `OpenTuring.SetTheory.Graphs.relationConjugate_range,
  `OpenTuring.SetTheory.Actions.GroupAction.eq_of_agree_on_support]
