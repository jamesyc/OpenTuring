module
public import Turing.Theory.ZF.ORear.SevenHead.Compiler
public import ZF171.Internal.FFLArithmetic

/-! Specialize the shared internal proof translation to the published checker. -/
@[expose] public section
namespace ZF171.Calibration.Decoding
alias gate := Turing.Theory.ZF.ORear.SevenHead.Calibration.Decoding.gate
end ZF171.Calibration.Decoding

namespace ZF171.CompactProof
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding ZF171.FFLArithmetic
open Turing.ClassicalProof.Arithmetic Turing.ClassicalProof.Arithmetic.PAM
open Turing.ClassicalProof.Arithmetic.Internal
open Turing.Theory.ZF.ORear.Internal
open Turing.Halting
open Turing.Theory.ZF.ORear.SevenHead Turing.Theory.ZF.ORear.SevenHead.FFLCompactCodes
open Turing.Theory.ZF.ORear.SevenHead.CompactProof
variable {A : Type} [ORingStructure A] [A↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance : PAModel A := FFLArithmetic.namedModel

/-- Old refutation implies the actual O'Rear refutation sentence in the
same arithmetic model, with no assumption on its proof lengths. -/
theorem refutation_of_compile
    (head : ∀ (K : PAM A) (x : A), wrap x + 8 ≤ K → cAxiom x →
      Line K (CompactSyntax.decode (wrap x)))
    (h : D.val.Evalb ![(1 : A)]) : FFLArithmetic.refutation.Evalb (M := A) ![] :=
  (FFLArithmetic.refutation_iff_orear A).mpr
    (ndProvA_bot_to_mzfInconsistent (compile_trace head h))

end ZF171.CompactProof
