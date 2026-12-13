module
public import OpenTuring.Theory.ZF.ORear.Internal.ZFToCGB2
public import OpenTuring.Theory.ZF.ORear.SevenHead.Compiler

@[expose] public section
namespace OpenTuring.Theory.ZF.ORear
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open OpenTuring.Halting
open OpenTuring.Arithmetic.Model
open OpenTuring.ClassicalProof.Arithmetic OpenTuring.ClassicalProof.Arithmetic.Internal
attribute [local instance] OpenTuring.Arithmetic.NativePA.arithmeticStructure

theorem checker_to_cgb2 {A : Type} [ORingStructure A] [A↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (h : D.val.Evalb ![(1 : A)]) : CInconsistentA (PAM A) := by
  let : PAModel A := OpenTuring.Arithmetic.NativePA.model
  exact Internal.mzfInconsistent_to_cInconsistentA
    (Internal.ndProvA_bot_to_mzfInconsistent (SevenHead.CompactProof.refutation h))

end OpenTuring.Theory.ZF.ORear
