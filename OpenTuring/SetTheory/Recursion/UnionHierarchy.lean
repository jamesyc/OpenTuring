module
public import OpenTuring.SetTheory.Recursion.UnionHierarchy.Step
public import OpenTuring.SetTheory.Recursion.FoundationSemantics

/-! Realize a successor/limit hierarchy through Foundation's ZF ordinal
recursion. The successor operation and its formula reading are supplied by
the caller. Import UnionHierarchy.Step for the Zermelo-only step interface. -/
@[expose] public section

namespace OpenTuring.SetTheory.Recursion.UnionHierarchy

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Instantiate ordinal recursion with a successor operation and its defining graph. -/
noncomputable def construction (next : V → V) {nextDef : SetTheorySemisentence 2}
    (defined : DefinedFunction (fun v : Fin 1 → V => next (v 0)) nextDef) :
    Construction V (blueprint nextDef) where
  map := fun base history => step next (base 0) history
  map_defined := step_defines next defined


end OpenTuring.SetTheory.Recursion.UnionHierarchy
