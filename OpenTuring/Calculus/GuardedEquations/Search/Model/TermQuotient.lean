module
public import OpenTuring.Calculus.GuardedEquations.Search.Model.WordQuotient
public import OpenTuring.Calculus.GuardedEquations.Search.Model.CodedRewrite
public import OpenTuring.Calculus.RelationEquations.Guarded.ModelEquations

open OpenTuring.Arithmetic.CodedVector (appendVector appendVector_assoc appendVector_cons appendVector_empty_suffix appendVector_nil)
@[expose] public section

namespace OpenTuring.Equational.SearchProgram

open OpenTuring.Calculus.RelationEquations
open OpenTuring.Arithmetic.Machine.SourceWords
open OpenTuring.Calculus.RelationEquations.Guarded.Templates (Pattern)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

def wordCongruence (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] : WordCongruence M where
  r := ModelDerives
  iseqv := ⟨ModelDerives.refl, ModelDerives.symm, ModelDerives.trans⟩
  context := ModelDerives.context

abbrev ModelClass (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] := (wordCongruence M).ModelClass
abbrev ClosedClass (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] := (wordCongruence M).ClosedClass

abbrev modelClass := (wordCongruence M).modelClass

theorem modelClass_eq {a b : M} : modelClass a = modelClass b ↔ ModelDerives a b :=
  (wordCongruence M).modelClass_eq

noncomputable abbrev quotientApply := (wordCongruence M).quotientApply

theorem quotientApply_class (tag : Nat) (args : List M) :
    quotientApply tag (args.map modelClass) = modelClass (modelApplication (tag : M) args) :=
  (wordCongruence M).quotientApply_class tag args

def ModelSafe (x : ModelClass M) : Prop :=
  ∃ t : M, ClosedVector 3 t ∧ modelClass t = x

theorem modelSafe_of_closed {a : M} (guard : ClosedVector 3 a) : ModelSafe (modelClass a) :=
  (wordCongruence M).modelSafe_of_closed guard

abbrev closedClass := (wordCongruence M).closedClass

noncomputable abbrev closedRep := (wordCongruence M).closedRep

theorem closedRep_valid (x : ClosedClass M) : ClosedVector 0 (closedRep x) :=
  (wordCongruence M).closedRep_valid x

noncomputable abbrev closedApply := (wordCongruence M).closedApply

theorem closedApply_value (tag : Nat) (args : List (ClosedClass M)) :
    (closedApply tag args).val = quotientApply tag (args.map Subtype.val) :=
  (wordCongruence M).closedApply_value tag args

noncomputable abbrev modelClosedAlgebra := (wordCongruence M).modelClosedAlgebra

noncomputable abbrev modelAlgebra := (wordCongruence M).modelAlgebra

@[simp] theorem closedRep_class (x : ClosedClass M) : modelClass (closedRep x) = x.val :=
  (wordCongruence M).closedRep_class x

theorem closedAlgebra_eval (v : Fin 4 → ClosedClass M) (p : Pattern) :
    ((modelClosedAlgebra (M := M)).eval v p).val = (modelAlgebra (M := M)).eval (Subtype.val ∘ v) p :=
  (wordCongruence M).closedAlgebra_eval v p

theorem modelAlgebra_eval (values : M) (p : Pattern) :
    (modelAlgebra (M := M)).eval (fun i => modelClass values.[(i.val : M)]) p =
      modelClass (modelTemplate values p) :=
  (wordCongruence M).modelAlgebra_eval values p

theorem modelClosedAlgebra_models : (modelClosedAlgebra (M := M)).ModelsOn (ModelSafe ∘ Subtype.val) := by
  refine ⟨?_,?_⟩
  · intro eq listed a b c d safe
    obtain ⟨dWord,guard,hd⟩ := safe
    let values : M := ?[closedRep a,closedRep b,closedRep c,dWord]
    have third : (3 : M) = 2+1 := by
      exact_mod_cast (show (3 : Nat) = 2+1 by decide)
    have dEntry : values.[3] = dWord := by
      rw [third]
      simp only [values,nth_adjoin_succ,nth_adjoin_two,nth_adjoin_one,nth_adjoin_zero]
    have size : len values = 4 := by
      simp only [values,len_adjoin,len_nil,zero_add]
      exact_mod_cast (show (1 : Nat)+1+1+1 = 4 by decide)
    have typed : ModelSubstitution values :=
      ⟨size,by simpa [values] using closedRep_valid a,by simpa [values] using closedRep_valid b,
        by simpa [values] using closedRep_valid c,by rwa [dEntry]⟩
    have valuation : Subtype.val ∘ NativeAlgebra.valuation a b c d =
        (fun i : Fin 4 => modelClass values.[(i.val : M)]) := by
      funext i
      have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases cases with rfl | rfl | rfl | rfl
      · simp [NativeAlgebra.valuation,values]
      · simp [NativeAlgebra.valuation,values]
      · simp [NativeAlgebra.valuation,values]
      · change d.val = modelClass values.[3]
        rwa [dEntry,hd]
    apply Subtype.ext
    rw [closedAlgebra_eval,closedAlgebra_eval,valuation,modelAlgebra_eval,modelAlgebra_eval]
    apply modelClass_eq.mpr
    apply ModelDerives.single
    exact ⟨eq,listed,values,0,0,typed,Or.inl (by
      simp [modelMatch,contextWord])⟩
  · apply modelSafe_of_closed
    exact closed_application 3 3 [] le_rfl (by simp)

theorem modelSafe_closed_constructor {x y z : ClosedClass M}
    (sx : ModelSafe x.val) (sy : ModelSafe y.val) (sz : ModelSafe z.val) :
    let A := modelClosedAlgebra (M := M)
    ModelSafe (A.meet (A.product x (A.converse y)) (A.nand y z)).val := by
  obtain ⟨a,ha,ea⟩ := sx
  obtain ⟨b,hb,eb⟩ := sy
  obtain ⟨c,hc,ec⟩ := sz
  let conv := modelApplication (4 : M) [b]
  let prod := modelApplication (4 : M) [a,conv]
  let nand := modelApplication (3 : M) [b,c]
  let both := modelApplication (3 : M) [prod,nand]
  have vc : ClosedVector 3 conv := closed_application 3 4 [b]
    (by exact_mod_cast (show 3 ≤ (4 : Nat) by decide)) (by simpa using hb)
  have vp : ClosedVector 3 prod := closed_application 3 4 [a,conv]
    (by exact_mod_cast (show 3 ≤ (4 : Nat) by decide)) (by simpa using And.intro ha vc)
  have vn : ClosedVector 3 nand := closed_application 3 3 [b,c] le_rfl
    (by simpa using And.intro hb hc)
  have vb : ClosedVector 3 both := closed_application 3 3 [prod,nand] le_rfl
    (by simpa using And.intro vp vn)
  refine ⟨modelApplication 3 [both],closed_application 3 3 [both] le_rfl (by simpa using vb),?_⟩
  change modelClass (modelApplication 3 [both]) =
    (closedApply 3 [closedApply 3 [closedApply 4 [x,closedApply 4 [y]],closedApply 3 [y,z]]]).val
  simp only [closedApply_value,List.map_cons,List.map_nil,← ea,← eb,← ec]
  rw [show quotientApply 4 [modelClass b] = modelClass conv from quotientApply_class 4 [b],
    show quotientApply 4 [modelClass a, modelClass conv] = modelClass prod from
      quotientApply_class 4 [a,conv],
    show quotientApply 3 [modelClass b, modelClass c] = modelClass nand from
      quotientApply_class 3 [b,c],
    show quotientApply 3 [modelClass prod, modelClass nand] = modelClass both from
      quotientApply_class 3 [prod,nand]]
  exact (quotientApply_class 3 [both]).symm

end OpenTuring.Equational.SearchProgram
