module
public import OpenTuring.Calculus.GuardedEquations.Search.Model.TermQuotient
public import OpenTuring.Calibration.Ground.GroundTerms

open OpenTuring.Arithmetic.CodedVector (appendVector_empty_suffix)
@[expose] public section

namespace OpenTuring.Equational.SearchProgram

open OpenTuring.Calculus.RelationEquations
open OpenTuring.Calibration (FilterLanguage FunctionSymbol)
open OpenTuring.Arithmetic.Machine.SourceWords
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def selectorConst (tag : Nat) : M :=
  modelApplication (tag : M) []

noncomputable def selectorUnary (tag : Nat) (a : M) : M :=
  modelApplication (tag : M) [a]

noncomputable def selectorBinary (tag : Nat) (a b : M) : M :=
  modelApplication (tag : M) [a,b]

@[definability] theorem selectorUnary_definable (tag : Nat) : 𝚺ᴬ₁-Function₁ (selectorUnary (M := M) tag) := by
  change 𝚺ᴬ₁.Definable (fun v : Fin 2 → M => v 0 = selectorUnary tag (v 1))
  simp only [selectorUnary,modelApplication,joinVectors,appendVector_empty_suffix]
  definability

@[definability] theorem selectorBinary_definable (tag : Nat) : 𝚺ᴬ₁-Function₂ (selectorBinary (M := M) tag) := by
  change 𝚺ᴬ₁.Definable (fun v : Fin 3 → M => v 0 = selectorBinary tag (v 1) (v 2))
  simp only [selectorBinary,modelApplication,joinVectors,appendVector_empty_suffix]
  definability

noncomputable def selectorTop : M := selectorBinary 3 (selectorUnary 3 (selectorConst 2)) (selectorConst 2)
noncomputable def selectorMeet (a b : M) : M := selectorUnary 3 (selectorBinary 3 a b)

@[definability] theorem selectorMeet_definable : 𝚺ᴬ₁-Function₂ (selectorMeet (M := M)) := by
  letI : 𝚺ᴬ₁-Function₁ (selectorUnary (M := M) 3) := selectorUnary_definable 3
  exact Bounding.HierarchySymbol.DefinableFunction₁.comp (F := selectorUnary 3)
    (selectorBinary_definable 3)

/-- Arithmetic version of the reserved-code test in the recovered algebra. -/
def SafeCode (a : M) : Prop := ∃ t, ClosedVector 3 t ∧ ModelDerives t a

theorem safeCode_definable : 𝚺ᴬ₁-Predicate (SafeCode (M := M)) := by
  have validity := closedVector_definable (M := M)
  have rewrites := modelDerives_definable (M := M)
  unfold SafeCode
  definability

theorem safeCode_class (a : M) : SafeCode a ↔ ModelSafe (modelClass a) := by
  simp [SafeCode,ModelSafe,modelClass_eq]

noncomputable def selectorLocal (a : M) : M := by
  classical
  exact if π₂ a = 0 ∧ SafeCode (π₁ a) then π₁ a else selectorConst 3

theorem selectorLocal_definable : 𝚺ᴬ_[2]-Function₁ (selectorLocal (M := M)) := by
  let P := fun x : M => π₂ x = 0 ∧ SafeCode (π₁ x)
  have valid := safeCode_definable (M := M)
  have p : 𝚺ᴬ₁-Predicate P := by unfold P; definability
  have pYes : 𝚺ᴬ_[2]-Predicate P := p.of_lt (by decide)
  have neg : 𝚷ᴬ_[1]-Predicate (fun x => ¬P x) := Bounding.HierarchySymbol.Definable.not (Γ := 𝚷) p
  have pNo : 𝚺ᴬ_[2]-Predicate (fun x => ¬P x) := neg.of_lt (by decide)
  have form : 𝚺ᴬ_[2].Definable (fun v : Fin 2 → M =>
      (P (v 1) ∧ v 0 = π₁ (v 1)) ∨ (¬P (v 1) ∧ v 0 = selectorConst 3)) := by
    have yes : 𝚺ᴬ_[2].Definable (fun v : Fin 2 → M => v 0 = π₁ (v 1)) := by definability
    have no : 𝚺ᴬ_[2].Definable (fun v : Fin 2 → M => v 0 = selectorConst 3) := by definability
    exact ((pYes.retraction (fun _ => 1)).and yes).or ((pNo.retraction (fun _ => 1)).and no)
  refine form.of_iff (fun v => ?_)
  classical
  by_cases h : P (v 1)
  · simp [selectorLocal,show π₂ (v 1) = 0 ∧ SafeCode (π₁ (v 1)) from h,h]
  · simp [selectorLocal,show ¬(π₂ (v 1) = 0 ∧ SafeCode (π₁ (v 1))) from h,h]

noncomputable def selectorLeftProduct (a b : M) : M := selectorBinary 4 a (selectorUnary 4 b)

@[definability] theorem selectorLeftProduct_definable :
    𝚺ᴬ₁-Function₂ (selectorLeftProduct (M := M)) := by
  letI : 𝚺ᴬ₁-Function₂ (selectorBinary (M := M) 4) := selectorBinary_definable 4
  exact Bounding.HierarchySymbol.DefinableFunction₂.comp (F := selectorBinary 4)
    (.var 0) ((selectorUnary_definable 4).retraction ![1])

noncomputable def selectorNode (a b c : M) : M :=
  selectorMeet (selectorLeftProduct (selectorLocal a) (selectorLocal b))
    (selectorBinary 3 (selectorLocal b) (selectorLocal c))

theorem selectorNode_definable : 𝚺ᴬ_[2]-Function₃ (selectorNode (M := M)) := by
  have localDef := selectorLocal_definable (M := M)
  have meetDef : 𝚺ᴬ_[2]-Function₂ (selectorMeet (M := M)) := selectorMeet_definable.of_lt (by decide)
  have prodDef : 𝚺ᴬ_[2]-Function₂ (selectorLeftProduct (M := M)) := selectorLeftProduct_definable.of_lt (by decide)
  have binDef : 𝚺ᴬ_[2]-Function₂ (selectorBinary (M := M) 3) := (selectorBinary_definable 3).of_lt (by decide)
  unfold selectorNode
  definability

noncomputable def selectorSubset : M :=
  selectorUnary 3 (selectorBinary 4 (selectorUnary 4 (selectorConst 2)) (selectorUnary 3 (selectorConst 2)))

noncomputable def selectorStages : M :=
  let choose := selectorUnary 1 (selectorSubset : M)
  selectorBinary 4 (selectorUnary 4 choose) choose

noncomputable def selectorConstant : Constant → M
  | .D => ⟪selectorConst 1,0⟫
  | .J => ⟪selectorConst 0,0⟫
  | .E => ⟪selectorConst 2,0⟫
  | .I => ⟪selectorConst 5,1⟫
  | .U => ⟪selectorTop,1⟫
  | .T => ⟪selectorSubset,1⟫
  | .S => ⟪selectorStages,1⟫

noncomputable def selectorComplement (a : M) : M :=
  ⟪selectorUnary 3 (π₁ a),1-π₂ a⟫

noncomputable def selectorConverse (a : M) : M :=
  ⟪selectorUnary 4 (π₁ a),π₂ a⟫

noncomputable def selectorChoice (a : M) : M :=
  ⟪selectorMeet (selectorUnary 1 (π₁ a)) (π₁ a),π₂ a⟫

noncomputable def selectorNand (a b : M) : M :=
  ⟪selectorBinary 3 (π₁ a) (π₁ b),1-π₂ a*π₂ b⟫

noncomputable def selectorProduct (a b : M) : M :=
  ⟪selectorBinary 4 (π₁ a) (π₁ b),1-(1-π₂ a*π₂ b)⟫

noncomputable def selectorCodedLocal (a : M) : M := ⟪selectorLocal a,0⟫
noncomputable def selectorCodedNode (a b c : M) : M := ⟪selectorNode a b c,0⟫

noncomputable def selectorApplication : {k : Nat} → FunctionSymbol k → (Fin k → M) → M
  | _, .constant c, _ => selectorConstant c
  | _, .complement, a => selectorComplement (a 0)
  | _, .converse, a => selectorConverse (a 0)
  | _, .choose, a => selectorChoice (a 0)
  | _, .localRelation, a => selectorCodedLocal (a 0)
  | _, .nand, a => selectorNand (a 0) (a 1)
  | _, .product, a => selectorProduct (a 0) (a 1)
  | _, .node, a => selectorCodedNode (a 0) (a 1) (a 2)

end OpenTuring.Equational.SearchProgram
