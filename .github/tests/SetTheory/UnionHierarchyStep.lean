module
import OpenTuring.SetTheory.Recursion.UnionHierarchy.Step

set_option warningAsError true

assert_not_imported OpenTuring.SetTheory.Recursion.UnionHierarchy
  OpenTuring.SetTheory.Recursion.FoundationSemantics
  Foundation.FirstOrder.SetTheory.Recursion
  Foundation.FirstOrder.SetTheory.ZF.Basic Foundation.FirstOrder.SetTheory.ZF.Model
  Foundation.FirstOrder.SetTheory.ZF.ZF
  OpenTuring.SetTheory.Classes.RelativeConstructibleSemantics
  OpenTuring.SetTheory.Classes.RelativeConstructibleSemantics OpenTuring.Theory.I0.Axiom

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Recursion

section OneStep

variable {V : Type u} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

example : DefinedFunction (fun v : Fin 2 → V => UnionHierarchy.step power (v 1) (v 0))
    (UnionHierarchy.stepDef power.dfn) :=
  UnionHierarchy.step_defines power power.defined

example (seed history : V) (zero : lh history = ∅) :
    UnionHierarchy.step power seed history = seed :=
  UnionHierarchy.step_of_zero power seed history zero

example (seed history : V) (nonzero : lh history ≠ ∅)
    (successor : lh history = succ (⋃ˢ lh history)) :
    UnionHierarchy.step power seed history = ℘ (znth history (⋃ˢ lh history)) :=
  UnionHierarchy.step_of_successor power seed history nonzero successor

example (seed history : V) (nonzero : lh history ≠ ∅)
    (limit : lh history ≠ succ (⋃ˢ lh history)) :
    UnionHierarchy.step power seed history = ⋃ˢ range history :=
  UnionHierarchy.step_of_limit power seed history nonzero limit

end OneStep
