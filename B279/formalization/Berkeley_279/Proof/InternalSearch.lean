module
public import Berkeley_279.Calibration.ModelCalibration
public import Berkeley_279.Source.ArithmeticQuotation
public import OpenTuring.Calculus.CGB2.BeforeAX.Internal.Completeness
@[expose] public section

namespace Berkeley_279.Native.Model
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open OpenTuring.ClassicalProof.Arithmetic OpenTuring.ClassicalProof.Arithmetic.Internal
open OpenTuring.Arithmetic.Model OpenTuring.Arithmetic.NativePA OpenTuring.Calculus.CGB2.BeforeAX.Internal
open OpenTuring.Arithmetic.Machine

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance : PAStructure V := arithmeticStructure V
local instance : PAModel V := model

/-- The actual internal compiler and scheduler, followed by the verified
physical implementation, turn a compiled contradiction into halting of the
literal 279-state machine. The proof allows nonstandard proof and run lengths. -/
theorem actual_halts_of_compiles
    (proof : Compiles (Source.extraAxiomsA (A := PAM V)) (ofNatA (PAM V) 1)) :
    (haltsDef Berkeley_279.Machine.machine).val.Evalb (![] : Fin 0 → V) :=
  actual_halts_of_proof_search
    (halts_of_compiles (pam_models_PA (M := V))
      (Source.resetA (pam_models_PA (M := V))) proof)

end Berkeley_279.Native.Model
