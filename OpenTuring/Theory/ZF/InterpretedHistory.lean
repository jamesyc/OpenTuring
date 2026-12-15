module

public import OpenTuring.Arithmetic.NativePA.Model
public import OpenTuring.ClassicalProof.Arithmetic.Translation
public import OpenTuring.SetTheory.Arithmetic.InterpretedRun
public import OpenTuring.Theory.ZF.Adapters.Membership
public import OpenTuring.Theory.ZF.FoundationOmega
public import OpenTuring.SetTheory.Omega.Peano
public import OpenTuring.Theory.ZF.Foundation.Models.ZF

open OpenTuring.Logic.Membership

/-! Identify the native FFL semiring on internal ω with the arithmetic carrier
used to construct set-coded finite tape histories. -/

@[expose] public section
namespace OpenTuring.Theory.ZF.FoundationOmega
open OpenTuring.FirstOrder (DirectTranslation)
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.OmegaInterpretation
open _root_.FirstOrder _root_.FirstOrder.Language OpenTuring.Arithmetic.Model
open OpenTuring.Arithmetic.Model.BinaryHistory
open OpenTuring.ClassicalProof.Arithmetic
open OpenTuring.SetTheory.Arithmetic OpenTuring.SetTheory.Membership
attribute [local instance] OpenTuring.Arithmetic.NativePA.arithmeticStructure

variable {N : Nat} [NeZero N] {machine : OpenTuring.Machine.Binary.Terminal.TM N}

/-- Reify an internal PA trace in a ZF model using its pure membership schemas. -/
theorem history_of_sigma1 {B : Type} [L_arith.Structure B] {U : Type u} {R : U → U → Prop}
    (I : OmegaPresentation B R) (hPA : B ⊨ PA) (M : OpenTuring.Theory.ZF.Model R)
    (h : B ⊨ sigma1Halts machine) :
    HaltingHistory R (BinaryStep R Fin.val machine.partialTable)
      (BlankStart R 0) (MissingBinaryRow R Fin.val machine.partialTable) :=
  I.history_of_sigma1 hPA
    (OpenTuring.Logic.FirstOrder.ZFModel.extensional M (fun _ => I.val (zeroA B)))
    (OpenTuring.Logic.FirstOrder.ZFModel.pairing M (fun _ => I.val (zeroA B)))
    (OpenTuring.Logic.FirstOrder.ZFModel.pureSchemas M).replacement h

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
      rw [val_add, val_one, h1, add_succ _ _ zero_mem_ω, OpenTuring.OmegaInterpretation.add_zero]
    | add => exact val_add _ _
    | mul => exact val_mul _ _
  map_rel' := by intro n r; exact _root_.Empty.elim r

/-- Transport the PA halting sentence evaluated on Foundation's interpreted ω
to a membership history in the original model. Its length is internal to V. -/
theorem history_of_interpreted_run (h : PAM A ⊨ sigma1Halts machine) :
    let E := fun x y : V => x ∈ y
    HaltingHistory E (BinaryStep E Fin.val machine.partialTable)
      (BlankStart E 0) (MissingBinaryRow E Fin.val machine.partialTable) := by
  have M := OpenTuring.SetTheory.Representation.NDSemantics.all_source_zf_axioms_valid V
  apply history_of_sigma1 (presentation V) (peano V M) M
  exact (StrongHomClass.elementarilyEquivalent (L := L_arith) (omegaEquiv V)).realize_sentence
    (sigma1Halts machine) |>.mp h

end OpenTuring.Theory.ZF.FoundationOmega
