module
import OpenTuring.SetTheory.Recursion.UnionHierarchy

set_option warningAsError true

assert_not_imported OpenTuring.SetTheory.Classes.RelativeConstructibleSemantics
  OpenTuring.SetTheory.Classes.RelativeConstructibleSemantics OpenTuring.Theory.I0.Axiom

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Recursion


section OrdinalRecursion

variable {V : Type u} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

example (seed : V) (α : Ordinal V) :
    ∃ f : V, Seq f ∧ lh f = (α : V) ∧
      (∀ β ∈ (α : V), znth f β =
        (UnionHierarchy.construction power power.defined).result ![seed] β) ∧
      (UnionHierarchy.construction power power.defined).result ![seed] (α : V) =
        UnionHierarchy.step power seed f :=
  (UnionHierarchy.construction power power.defined).result_history ![seed] α

end OrdinalRecursion
