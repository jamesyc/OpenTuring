module

public import Turing.Arithmetic.NativePA.Model
public import Turing.ClassicalProof.Arithmetic.Translation
public import Turing.SetTheory.Arithmetic.InterpretedRun
public import Turing.SetTheory.Membership.ZF
public import Turing.Theory.ZF.FoundationOmega
public import Turing.SetTheory.Omega.Peano
public import Turing.Theory.ZF.Foundation.Models.ZF

open Turing.Logic.Membership

/-! Identify the native FFL semiring on internal ω with the arithmetic carrier
used to construct set-coded finite tape histories. -/

@[expose] public section
namespace Turing.Theory.ZF.FoundationOmega
open Turing.FirstOrder (DirectTranslation)
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open Turing.OmegaInterpretation
open _root_.FirstOrder _root_.FirstOrder.Language Turing.Arithmetic.Model
open Turing.Arithmetic.Model.BinaryHistory
open Turing.ClassicalProof.Arithmetic
open Turing.SetTheory.Arithmetic Turing.SetTheory.Membership
attribute [local instance] Turing.Arithmetic.NativePA.arithmeticStructure

variable {N : Nat} [NeZero N] {machine : Turing.Machine.Binary.Terminal.TM N}

/-- Reify an internal PA trace in a ZF model using its pure membership schemas. -/
theorem history_of_sigma1 {B : Type} [L_arith.Structure B] {U : Type u} {R : U → U → Prop}
    (I : OmegaPresentation B R) (hPA : B ⊨ PA) (M : Turing.Theory.ZF.Model R)
    (h : B ⊨ sigma1Halts machine) :
    HaltingHistory R (BinaryStep R Fin.val machine.partialTable)
      (BlankStart R 0) (MissingBinaryRow R Fin.val machine.partialTable) :=
  I.history_of_sigma1 hPA
    (Turing.Logic.FirstOrder.ZFModel.extensional M (fun _ => I.val (zeroA B)))
    (Turing.Logic.FirstOrder.ZFModel.pairing M (fun _ => I.val (zeroA B)))
    (Turing.Logic.FirstOrder.ZFModel.pureSchemas M).replacement h

variable (V : Type) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "A" => arithmeticTranslation.Model V


/-- The carriers agree pointwise on underlying objects of the given ZF model. -/
noncomputable def omegaEquiv : PAM A ≃[L_arith] Numbers V where
  toFun x := ⟨x.raw.val, model_mem_omega x.raw⟩
  invFun x := ⟨⟨x.val, by simpa [DirectTranslation.Dom, arithmeticTranslation,
      Semiformula.Operator.val] using x.isNat⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_fun' := by
    intro n f v
    apply FoundationOmega.extval
    cases f with
    | zero => exact val_zero
    | succ =>
      change ((v 0).raw + 1).val = succ (v 0).raw.val
      have h1 : (1 : V) = succ (0 : V) := by simp [one_def, zero_def, succ]
      rw [val_add, val_one, h1, add_succ _ _ zero_mem_ω, Turing.OmegaInterpretation.add_zero]
    | add => exact val_add _ _
    | mul => exact val_mul _ _
  map_rel' := by intro n r; exact _root_.Empty.elim r

/-- Transport the PA halting sentence evaluated on Foundation's interpreted ω
to a membership history in the original model. Its length is internal to V. -/
theorem history_of_interpreted_run (h : PAM A ⊨ sigma1Halts machine) :
    let E := fun x y : V => x ∈ y
    HaltingHistory E (BinaryStep E Fin.val machine.partialTable)
      (BlankStart E 0) (MissingBinaryRow E Fin.val machine.partialTable) := by
  have M := Turing.SetTheory.Representation.NDSemantics.all_source_zf_axioms_valid V
  apply history_of_sigma1 (presentation V) (peano V M) M
  exact (StrongHomClass.elementarilyEquivalent (L := L_arith) (omegaEquiv V)).realize_sentence
    (sigma1Halts machine) |>.mp h

end Turing.Theory.ZF.FoundationOmega
