module

public import ZF171.Internal.PAEquivalence
public import OpenTuring.Arithmetic.NativePA.Definability

/-! Read ordinary Peano-arithmetic formulas on the carrier of a Foundation arithmetic
model. Bound variables in Foundation count inwards from the most recent binder.
The environment below keeps this convention independent of named binders. -/

@[expose] public section
namespace ZF171.FFLArithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open OpenTuring.ClassicalProof OpenTuring.ClassicalProof.Arithmetic OpenTuring.ClassicalProof.Arithmetic.Translation
open OpenTuring.Arithmetic.Model
open OpenTuring.Arithmetic.Model.BinaryHistory

scoped instance named (M : Type*) [ORingStructure M] : PAStructure M :=
  OpenTuring.Arithmetic.NativePA.arithmeticStructure M

theorem namedModel {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] : PAModel M :=
  OpenTuring.Arithmetic.NativePA.model

section Mathlib
open _root_.FirstOrder _root_.FirstOrder.Language
open ZF171.Internal
open OpenTuring.Theory.ZF.ORear.Internal OpenTuring.ClassicalProof.Arithmetic.Internal OpenTuring.ClassicalProof.Arithmetic.PAM

scoped instance arithmetic (A : Type) [ORingStructure A] : L_arith.Structure A where
  funMap
    | .zero, _ => 0
    | .succ, v => v 0 + 1
    | .add, v => v 0 + v 1
    | .mul, v => v 0 * v 1
  RelMap r _ := _root_.Empty.elim r

variable (A : Type) [ORingStructure A]

/-- The named arithmetic wrapper is isomorphic to the original carrier. -/
def unwrap : PAM A ≃[L_arith] A where
  toFun := PAM.raw
  invFun := PAM.mk
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_fun' := by intro n f v; cases f <;> rfl
  map_rel' := by intro n r; exact _root_.Empty.elim r

theorem peano [A↓[ℒₒᵣ] ⊧* 𝗣𝗔] : A ⊨ OpenTuring.Arithmetic.Model.PA := by
  have : PAModel A := namedModel
  exact (StrongHomClass.elementarilyEquivalent (L := L_arith) (unwrap A)).theory_model_iff.mp (pam_models_PA (M := A))

/-- A closed Foundation arithmetic sentence for the internal O'Rear proof search. -/
def refutation : ArithmeticSemisentence 0 :=
  OpenTuring.Arithmetic.NativePA.translateFormula (fun _ => .func Language.Zero.zero ![]) paZFInconsistent

theorem refutation_iff_orear [A↓[ℒₒᵣ] ⊧* 𝗣𝗔] :
    refutation.Evalb (M := A) ![] ↔ @MZFInconsistent A (named A) namedModel := by
  have : PAModel A := namedModel
  have h := OpenTuring.Arithmetic.NativePA.formula_eval (V := A) (n := 0) (ξ := _root_.Empty)
    paZFInconsistent (fun _ => .func Language.Zero.zero ![]) _root_.Empty.elim ![]
  exact h.trans <| (PAM.holdsIn_iff_raw (fun _ => (⟨0⟩ : PAM A)) paZFInconsistent).symm.trans <|
    paZFInconsistent_holdsIn_iff _

theorem refutation_iff_cgb2 [A↓[ℒₒᵣ] ⊧* 𝗣𝗔] :
    refutation.Evalb (M := A) ![] ↔ CInconsistentA (PAM A) := by
  have : PAModel A := namedModel
  exact (refutation_iff_orear A).trans
    ⟨mzfInconsistent_to_cInconsistentA, cInconsistentA_to_mzfInconsistent⟩

/-- The forward direction uses only proof compilation and the forward simulation. -/
theorem halts_of_refutation [A↓[ℒₒᵣ] ⊧* 𝗣𝗔] (h : refutation.Evalb (M := A) ![]) :
    A ⊨ sigma1Halts ZF171.Verification.candidate := by
  have : PAModel A := namedModel
  exact ((StrongHomClass.elementarilyEquivalent (L := L_arith) (unwrap A)).realize_sentence _).mp
    (sigma1Halts_of_cInconsistentA (pam_models_PA (M := A)) (mzfInconsistent_to_cInconsistentA ((refutation_iff_orear A).mp h)))

theorem refutation_iff_halts [A↓[ℒₒᵣ] ⊧* 𝗣𝗔] :
    refutation.Evalb (M := A) ![] ↔ A ⊨ sigma1Halts ZF171.Verification.candidate := by
  have : PAModel A := namedModel
  exact (refutation_iff_cgb2 A).trans <| (sigma1Halts_iff_cInconsistentA (pam_models_PA (M := A))
    (paDef_cProofA (paFun_proj 0)).toFinite).symm.trans <|
    (StrongHomClass.elementarilyEquivalent (L := L_arith) (unwrap A)).realize_sentence _

end Mathlib
end ZF171.FFLArithmetic
