module
import OTAxiomCheck
import OpenTuring.SetTheory.Classes.FoundationIsomorphism

set_option warningAsError true
assert_not_imported OpenTuring.Theory.NF.Semantics OpenTuring.Theory.NFU.Semantics
assert_not_imported OpenTuring.SetTheory.Classes.ConstructibleOrder

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Classes
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

example {source target graph : V} (function : graph ∈ target ^ source) (onto : range graph = target)
    (reflects : ∀a b x y, (⟨a,x⟩ₖ : V) ∈ graph → (⟨b,y⟩ₖ : V) ∈ graph →
      (a = b ↔ x = y) ∧ (a ∈ b ↔ x ∈ y)) : PreservesSatisfaction source target graph :=
  satisfaction_of_graph_isomorphism function onto reflects

run_cmd OTAxiomCheck.check .exact OTAxiomCheck.standard [
  `OpenTuring.SetTheory.Classes.satisfaction_of_graph_isomorphism]
