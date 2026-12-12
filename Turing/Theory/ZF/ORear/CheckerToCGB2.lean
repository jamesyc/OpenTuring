module
public import Turing.Theory.ZF.ORear.Internal.ZFToCGB2
public import Turing.Theory.ZF.ORear.SevenHead.Compiler

@[expose] public section
namespace Turing.Theory.ZF.ORear
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open Turing.Halting
open Turing.Arithmetic.Model
open Turing.ClassicalProof.Arithmetic Turing.ClassicalProof.Arithmetic.Internal
attribute [local instance] Turing.Arithmetic.NativePA.arithmeticStructure

theorem checker_to_cgb2 {A : Type} [ORingStructure A] [A↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (h : D.val.Evalb ![(1 : A)]) : CInconsistentA (PAM A) := by
  let : PAModel A := Turing.Arithmetic.NativePA.model
  exact Internal.mzfInconsistent_to_cInconsistentA
    (Internal.ndProvA_bot_to_mzfInconsistent (SevenHead.CompactProof.refutation h))

end Turing.Theory.ZF.ORear
