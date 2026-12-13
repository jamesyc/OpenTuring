module
public import Berkeley_279.SetTheory.PrimitiveSemantics
public import OpenTuring.SetTheory.Graphs.SelfCode
@[expose] public section

namespace Berkeley_279.SetTheory.BerkeleySelfCode

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graph.SelfCode

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The equivalence is connected to the actual fourth emitted AST.  The
native `E` interpretation is arbitrary because that axiom uses membership
atoms only. -/
theorem emitted_axiom4_iff_selfGraphMovement (nativeE : V → V → Prop) (s : Nat → V) :
    Berkeley_279.Source.axiom4.eval (fun x y : V => x ∈ y) nativeE s ↔
      SelfGraphMovement (V := V) :=
  (eval_axiom4 (fun x y : V => x ∈ y) nativeE s).trans graphSentence_iff_selfGraphMovement

end Berkeley_279.SetTheory.BerkeleySelfCode
