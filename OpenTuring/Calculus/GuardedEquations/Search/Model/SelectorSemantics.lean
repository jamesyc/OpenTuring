module
public import OpenTuring.Calculus.GuardedEquations.Search.Model.SelectorValues
public import OpenTuring.Calculus.RelationEquations.Guarded.SelectorExtension
@[expose] public section

namespace OpenTuring.Equational.SearchProgram

open OpenTuring.Calculus.RelationEquations
open OpenTuring.Calibration (FunctionSymbol)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

def ValidSelectorCode (a : M) : Prop := ClosedVector 0 (π₁ a)

theorem validSelectorCode_definable : 𝚺ᴬ₁-Predicate (ValidSelectorCode (M := M)) := by
  have typed := closedVector_definable (M := M)
  unfold ValidSelectorCode
  definability

noncomputable def selectorNative (word : M) : ClosedClass M := by
  classical
  exact if h : ClosedVector 0 word then closedClass word h else modelClosedAlgebra.seed

noncomputable def selectorValue (a : M) : ClosedClass M × Bool :=
  (selectorNative (π₁ a),decide (π₂ a ≠ 0))

noncomputable abbrev selectorModel : Algebra (ClosedClass M × Bool) :=
  (modelClosedAlgebra (M := M)).selectorExtension (ModelSafe ∘ Subtype.val)

theorem selectorModel_models : (selectorModel (M := M)).Models Manifest.preceding :=
  (modelClosedAlgebra (M := M)).selectorExtension_models (ModelSafe ∘ Subtype.val)
    modelClosedAlgebra_models modelSafe_closed_constructor

theorem selectorNative_valid {w : M} (good : ClosedVector 0 w) :
    selectorNative w = closedClass w good := by
  classical
  simp [selectorNative,good]

theorem selectorConst_valid (tag : Nat) : ClosedVector 0 (selectorConst (M := M) tag) :=
  closed_application 0 _ [] (Arithmetic.zero_le _) (by simp)

theorem selectorUnary_valid (tag : Nat) {a : M} (good : ClosedVector 0 a) :
    ClosedVector 0 (selectorUnary tag a) :=
  closed_application 0 _ [a] (Arithmetic.zero_le _) (by simpa using good)

theorem selectorBinary_valid (tag : Nat) {a b : M} (goodA : ClosedVector 0 a) (goodB : ClosedVector 0 b) :
    ClosedVector 0 (selectorBinary tag a b) :=
  closed_application 0 _ [a,b] (Arithmetic.zero_le _) (by simpa using And.intro goodA goodB)

theorem selectorNative_const (tag : Nat) : selectorNative (selectorConst (M := M) tag) = closedApply tag [] := by
  rw [selectorNative_valid (selectorConst_valid _)]
  rfl

theorem selectorNative_unary (tag : Nat) {a : M} (good : ClosedVector 0 a) :
    selectorNative (selectorUnary tag a) = closedApply tag [selectorNative a] := by
  apply Subtype.ext
  rw [selectorNative_valid (selectorUnary_valid tag good),closedApply_value,selectorNative_valid good]
  exact (quotientApply_class tag [a]).symm

theorem selectorNative_binary (tag : Nat) {a b : M} (goodA : ClosedVector 0 a) (goodB : ClosedVector 0 b) :
    selectorNative (selectorBinary tag a b) = closedApply tag [selectorNative a,selectorNative b] := by
  apply Subtype.ext
  rw [selectorNative_valid (selectorBinary_valid tag goodA goodB),closedApply_value,
    selectorNative_valid goodA,selectorNative_valid goodB]
  exact (quotientApply_class tag [a,b]).symm

theorem selectorMeet_valid {a b : M} (goodA : ClosedVector 0 a) (goodB : ClosedVector 0 b) :
    ClosedVector 0 (selectorMeet a b) :=
  selectorUnary_valid 3 (selectorBinary_valid 3 goodA goodB)

theorem selectorNative_meet {a b : M} (goodA : ClosedVector 0 a) (goodB : ClosedVector 0 b) :
    selectorNative (selectorMeet a b) = (modelClosedAlgebra (M := M)).meet (selectorNative a) (selectorNative b) := by
  rw [selectorMeet,selectorNative_unary 3 (selectorBinary_valid 3 goodA goodB),selectorNative_binary 3 goodA goodB]
  rfl

theorem selectorLocal_valid {a : M} (good : ValidSelectorCode a) : ClosedVector 0 (selectorLocal a) := by
  unfold selectorLocal
  split
  · exact good
  · exact selectorConst_valid 3

theorem selectorNative_local {a : M} (good : ValidSelectorCode a) :
    selectorNative (selectorLocal a) =
      (modelClosedAlgebra (M := M)).decodeLocal (ModelSafe ∘ Subtype.val) (selectorValue a) := by
  classical
  have safe : SafeCode (π₁ a) ↔ ModelSafe (selectorNative (π₁ a)).val := by
    rw [selectorNative_valid good]
    exact safeCode_class _
  unfold selectorLocal NativeAlgebra.decodeLocal
  change (selectorNative (if π₂ a = 0 ∧ SafeCode (π₁ a) then π₁ a else selectorConst 3)) =
    (if decide (π₂ a ≠ 0) = true then modelClosedAlgebra.seed
      else if ModelSafe (selectorNative (π₁ a)).val then selectorNative (π₁ a) else modelClosedAlgebra.seed)
  by_cases bit : π₂ a = 0 <;> by_cases guard : SafeCode (π₁ a) <;>
    simp [bit, guard, ← safe, selectorNative_const] <;> rfl

theorem selectorSubset_valid : ClosedVector 0 (selectorSubset (M := M)) :=
  selectorUnary_valid 3 (selectorBinary_valid 4 (selectorUnary_valid 4 (selectorConst_valid 2))
    (selectorUnary_valid 3 (selectorConst_valid 2)))

theorem selectorTop_valid : ClosedVector 0 (selectorTop (M := M)) :=
  selectorBinary_valid 3 (selectorUnary_valid 3 (selectorConst_valid 2)) (selectorConst_valid 2)

theorem selectorStages_valid : ClosedVector 0 (selectorStages (M := M)) :=
  selectorBinary_valid 4 (selectorUnary_valid 4 (selectorUnary_valid 1 selectorSubset_valid))
    (selectorUnary_valid 1 selectorSubset_valid)

theorem selectorNative_subset : selectorNative (selectorSubset (M := M)) = modelClosedAlgebra.subsetValue := by
  have e := selectorConst_valid (M := M) 2
  unfold selectorSubset
  rw [selectorNative_unary 3 (selectorBinary_valid 4 (selectorUnary_valid 4 e) (selectorUnary_valid 3 e)),
    selectorNative_binary 4 (selectorUnary_valid 4 e) (selectorUnary_valid 3 e),
    selectorNative_unary 4 e, selectorNative_unary 3 e, selectorNative_const]
  rfl

theorem selectorNative_stages : selectorNative (selectorStages (M := M)) = modelClosedAlgebra.stageValue := by
  have p := selectorUnary_valid 1 (selectorSubset_valid (M := M))
  unfold selectorStages
  dsimp only
  rw [selectorNative_binary 4 (selectorUnary_valid 4 p) p, selectorNative_unary 4 p,
    selectorNative_unary 1 selectorSubset_valid,selectorNative_subset]
  rfl

theorem selectorNative_top : selectorNative (selectorTop (M := M)) = modelClosedAlgebra.topValue := by
  have e := selectorConst_valid (M := M) 2
  unfold selectorTop
  rw [selectorNative_binary 3 (selectorUnary_valid 3 e) e,selectorNative_unary 3 e,selectorNative_const]
  exact modelClosedAlgebra.top_literal modelClosedAlgebra_models.boolean

theorem selectorConstant_valid (c : Constant) : ValidSelectorCode (selectorConstant (M := M) c) := by
  cases c <;>
    simp only [selectorConstant,ValidSelectorCode,Arithmetic.pi₁_pair]
  · exact selectorConst_valid 1
  · exact selectorConst_valid 0
  · exact selectorTop_valid
  · exact selectorConst_valid 2
  · exact selectorConst_valid 5
  · exact selectorSubset_valid
  · exact selectorStages_valid

theorem selectorConstant_value (c : Constant) : selectorValue (selectorConstant (M := M) c) =
    (selectorModel (M := M)).constant c := by
  cases c <;> apply Prod.ext
  all_goals
    simp only [selectorConstant,selectorValue,Arithmetic.pi₁_pair,Arithmetic.pi₂_pair,
      NativeAlgebra.selectorExtension,NativeAlgebra.relationAlgebra,NativeAlgebra.selectorAlgebra,
      selectorNative_const,selectorNative_subset,selectorNative_stages,selectorNative_top]
  all_goals first | rfl | simp

theorem selectorApplication_valid {n : Nat} (f : FunctionSymbol n) (a : Fin n → M)
    (good : ∀ i, ValidSelectorCode (a i)) : ValidSelectorCode (selectorApplication f a) := by
  cases f
  case constant c => exact selectorConstant_valid c
  case complement => simpa only [selectorApplication,selectorComplement,ValidSelectorCode,Arithmetic.pi₁_pair]
    using selectorUnary_valid 3 (good 0)
  case converse => simpa only [selectorApplication,selectorConverse,ValidSelectorCode,Arithmetic.pi₁_pair]
    using selectorUnary_valid 4 (good 0)
  case choose => simpa only [selectorApplication,selectorChoice,ValidSelectorCode,Arithmetic.pi₁_pair]
    using selectorMeet_valid (selectorUnary_valid 1 (good 0)) (good 0)
  case localRelation => simpa only [selectorApplication,selectorCodedLocal,ValidSelectorCode,Arithmetic.pi₁_pair]
    using selectorLocal_valid (good 0)
  case nand => simpa only [selectorApplication,selectorNand,ValidSelectorCode,Arithmetic.pi₁_pair]
    using selectorBinary_valid 3 (good 0) (good 1)
  case product => simpa only [selectorApplication,selectorProduct,ValidSelectorCode,Arithmetic.pi₁_pair]
    using selectorBinary_valid 4 (good 0) (good 1)
  case node =>
    simp only [selectorApplication,selectorCodedNode,ValidSelectorCode,Arithmetic.pi₁_pair,selectorNode,selectorLeftProduct]
    exact selectorMeet_valid (selectorBinary_valid 4 (selectorLocal_valid (good 0))
      (selectorUnary_valid 4 (selectorLocal_valid (good 1))))
      (selectorBinary_valid 3 (selectorLocal_valid (good 1)) (selectorLocal_valid (good 2)))

noncomputable def selectorAlgebraApply : {n : Nat} → FunctionSymbol n → (Fin n → ClosedClass M × Bool) →
    ClosedClass M × Bool
  | _, .constant c, _ => selectorModel.constant c
  | _, .complement, v => selectorModel.neg (v 0)
  | _, .converse, v => selectorModel.converse (v 0)
  | _, .choose, v => selectorModel.choice (v 0)
  | _, .localRelation, v => selectorModel.localRel (v 0)
  | _, .nand, v => selectorModel.nand (v 0) (v 1)
  | _, .product, v => selectorModel.product (v 0) (v 1)
  | _, .node, v => selectorModel.node (v 0) (v 1) (v 2)

@[simp] theorem selector_item (word bit : M) :
    selectorValue (⟪word,bit⟫ : M) = (selectorNative word,decide (bit ≠ 0)) := by
  simp only [selectorValue,Arithmetic.pi₁_pair,Arithmetic.pi₂_pair]

private theorem bit_complement (b : M) : decide (1-b ≠ 0) = !(decide (b ≠ 0)) := by
  by_cases h : b = 0
  · simp [h]
  · have bound : (1 : M) ≤ b := pos_iff_one_le.mp (lt_of_le_of_ne (Arithmetic.zero_le _) (Ne.symm h))
    simp [Arithmetic.sub_spec_of_le bound,h]

private theorem bit_product (a b : M) :
    decide (a*b ≠ 0) = ((decide (a ≠ 0)) && (decide (b ≠ 0))) := by
  by_cases h : a = 0 <;> by_cases k : b = 0 <;> simp [h,k,mul_eq_zero]

/-- Evaluate a single source symbol in the recovered algebra. The arithmetic
word carries a representative of the first component and one Boolean flag. -/
theorem selectorApplication_value {n : Nat} (f : FunctionSymbol n) (a : Fin n → M)
    (good : ∀ i, ValidSelectorCode (a i)) :
    selectorValue (selectorApplication f a) = selectorAlgebraApply f (selectorValue ∘ a) := by
  cases f
  case constant c => exact selectorConstant_value c
  case complement =>
    refine (selector_item ..).trans (Prod.ext ?_ (bit_complement _))
    exact selectorNative_unary 3 (good 0)
  case converse =>
    refine (selector_item ..).trans (Prod.ext ?_ rfl)
    exact selectorNative_unary 4 (good 0)
  case choose =>
    refine (selector_item ..).trans (Prod.ext ?_ rfl)
    have h : ClosedVector 0 (π₁ (a 0)) := good 0
    rw [selectorNative_meet (selectorUnary_valid 1 h) h,selectorNative_unary 1 h]
    rfl
  case localRelation =>
    refine (selector_item ..).trans (Prod.ext ?_ (by change decide ((0 : M) ≠ 0) = false; simp))
    exact selectorNative_local (good 0)
  case nand =>
    refine (selector_item ..).trans (Prod.ext ?_ ?_)
    · exact selectorNative_binary 3 (good 0) (good 1)
    · exact (bit_complement _).trans (congrArg Bool.not (bit_product _ _))
  case product =>
    refine (selector_item ..).trans (Prod.ext ?_ ?_)
    · exact selectorNative_binary 4 (good 0) (good 1)
    · exact (bit_complement _).trans
        ((congrArg Bool.not (bit_complement _)).trans ((Bool.not_not _).trans (bit_product _ _)))
  case node =>
    refine (selector_item ..).trans (Prod.ext ?_ (by change decide ((0 : M) ≠ 0) = false; simp))
    have l := selectorLocal_valid (good 0)
    have m := selectorLocal_valid (good 1)
    have r := selectorLocal_valid (good 2)
    change selectorNative (selectorNode (a 0) (a 1) (a 2)) = _
    unfold selectorNode selectorLeftProduct
    rw [selectorNative_meet (selectorBinary_valid 4 l (selectorUnary_valid 4 m)) (selectorBinary_valid 3 m r),
      selectorNative_binary 4 l (selectorUnary_valid 4 m),selectorNative_unary 4 m,
      selectorNative_binary 3 m r,selectorNative_local (good 0),selectorNative_local (good 1),
      selectorNative_local (good 2)]
    rfl

end OpenTuring.Equational.SearchProgram
