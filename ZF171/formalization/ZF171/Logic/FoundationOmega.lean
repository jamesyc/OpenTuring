module
public import ZF171.Logic.InterpretedRun

@[expose] public section
namespace ZF171.Logic.FoundationOmega
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.Arithmetic.Model.BinaryHistory
export OpenTuring.Theory.ZF.FoundationOmega (Numbers presentation peano)

variable (V : Type) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "A" => Numbers V
local notation "E" => (fun x y : V => x ∈ y)

theorem internalHalts_of_omega_sigma1 (M : OpenTuring.Theory.ZF.Model E)
    (h : A ⊨ sigma1Halts ZF171.Verification.candidate) : RunSemantics.InternalHalts E :=
  ZF171.Logic.OmegaPresentation.internalHalts_of_sigma1 (presentation V) (peano V M) M h

end ZF171.Logic.FoundationOmega
