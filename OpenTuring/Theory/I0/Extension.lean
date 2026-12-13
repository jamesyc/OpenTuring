module
public import OpenTuring.Theory.I0.Axiom
public import OpenTuring.Logic.AxiomSet

/-! Adjoin the proper-ultrapower I₀ sentence to an arbitrary Foundation set theory. -/
@[expose] public section

namespace OpenTuring.Theory.I0.Foundation

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

def withI0 (base : SetTheory) : SetTheory := {p | OpenTuring.Logic.AxiomSet.adjoin (· ∈ base) properUltrapowerSentence p}

theorem models_withI0_iff {V : Type*} [SetStructure V] [Nonempty V] (base : SetTheory) :
    V↓[ℒₛₑₜ] ⊧* withI0 base ↔ V↓[ℒₛₑₜ] ⊧* base ∧ V↓[ℒₛₑₜ] ⊧ properUltrapowerSentence :=
  Semantics.ModelsSet.union_iff.trans (and_congr Iff.rfl Semantics.ModelsSet.singleton_iff)

end OpenTuring.Theory.I0.Foundation
