module
public import NFCS149.ModelProofs
public import OpenTuring.Calculus.BinaryImplication.NativePA
public import OpenTuring.Calculus.Applicative.RowAlgebra

/-! Actual ordinary row instances over every Foundation PA model. The
derivation predicate is exactly ModelProofs.Generated on the nominal carrier;
the constructors agree with the polynomial raw operations. No algebra law or
standardness of a derivation code is assumed. -/
@[expose] public section
namespace NFCS149.Interpretation.InternalNumerical

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Arithmetic.Model OpenTuring.Arithmetic.NativePA
open OpenTuring.Arithmetic.NativePA.Pairing
open OpenTuring.ClassicalProof.Arithmetic OpenTuring.ClassicalProof.Arithmetic.Internal
open OpenTuring.Calculus.Applicative
open OpenTuring.Search.CounterExpressions
attribute [local instance] OpenTuring.Arithmetic.NativePA.arithmeticStructure

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance : PAModel V := OpenTuring.Arithmetic.NativePA.model

noncomputable def primitive : RowAlgebra.Primitive V :=
  ⟨OpenTuring.Calculus.BinaryImplication.NativePA.atom,OpenTuring.Calculus.BinaryImplication.NativePA.imp⟩

noncomputable abbrev I : V → V → V := primitive.app
noncomputable abbrev E : V → V → V := primitive.imp
noncomputable abbrev H : V → V := primitive.header

noncomputable def Generated (formula : V) : Prop := ModelProofs.Generated (wrap formula)
noncomputable def Rel (left right : V) : Prop := Generated (I left right)

theorem model_positive {x : V} (positive : 0 < x) :
    ltA (PAM V) (zeroA (PAM V)) (wrap x) :=
  (ltA_pam_iff _ _).mpr (wrap_lt.mpr positive)

theorem model_zero : ofNatA (PAM V) 0 = wrap (0 : V) := rfl

theorem value_konst (a b c : V) :
    ModelSyntax.value .konst (wrap a) (wrap b) (wrap c) = wrap (I (I (I 0 (H c)) a) c) := by
  simp only [ModelSyntax.value,Calculus.expression,Calculus.headerExpr,
    ModelSyntax.eval_atomExpr (pam_models_PA (M := V)),ModelSyntax.eval_impExpr (pam_models_PA (M := V)),
    Calculus.rankExpr,Calculus.parameterExpr,Calculus.cacheExpr,Calculus.zeroExpr,
    CounterExpr.evalModel,ModelSyntax.inputs,Matrix.vecHead,Matrix.vecTail,Function.comp_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_succ,model_zero,
    OpenTuring.Calculus.BinaryImplication.NativePA.atom_wrap,
    OpenTuring.Calculus.BinaryImplication.NativePA.imp_wrap]
  rfl

theorem value_tester (a b c : V) :
    ModelSyntax.value .tester (wrap a) (wrap b) (wrap c) =
      wrap (E (I b c) (I (I (I (H c) b) a) a)) := by
  simp only [ModelSyntax.value,Calculus.expression,Calculus.headerExpr,
    ModelSyntax.eval_atomExpr (pam_models_PA (M := V)),ModelSyntax.eval_impExpr (pam_models_PA (M := V)),
    Calculus.rankExpr,Calculus.parameterExpr,Calculus.cacheExpr,Calculus.zeroExpr,
    CounterExpr.evalModel,ModelSyntax.inputs,Matrix.vecHead,Matrix.vecTail,Function.comp_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_succ,model_zero,
    OpenTuring.Calculus.BinaryImplication.NativePA.atom_wrap,
    OpenTuring.Calculus.BinaryImplication.NativePA.imp_wrap]
  rfl

theorem value_extensional (a b c : V) :
    ModelSyntax.value .extensional (wrap a) (wrap b) (wrap c) =
      wrap (I (I (I (H (I c (E c b))) (I b (E c b))) (I a b))
        (I (I (H c) b) (I a c))) := by
  simp only [ModelSyntax.value,Calculus.expression,Calculus.headerExpr,
    ModelSyntax.eval_atomExpr (pam_models_PA (M := V)),ModelSyntax.eval_impExpr (pam_models_PA (M := V)),
    Calculus.rankExpr,Calculus.parameterExpr,Calculus.cacheExpr,Calculus.zeroExpr,
    CounterExpr.evalModel,ModelSyntax.inputs,Matrix.vecHead,Matrix.vecTail,Function.comp_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_succ,model_zero,
    OpenTuring.Calculus.BinaryImplication.NativePA.atom_wrap,
    OpenTuring.Calculus.BinaryImplication.NativePA.imp_wrap]
  rfl

theorem value_congruence (a b c : V) :
    ModelSyntax.value .congruence (wrap a) (wrap b) (wrap c) =
      wrap (E (I a b) (I (I a c) (I b c))) := by
  simp only [ModelSyntax.value,Calculus.expression,Calculus.headerExpr,
    ModelSyntax.eval_atomExpr (pam_models_PA (M := V)),ModelSyntax.eval_impExpr (pam_models_PA (M := V)),
    Calculus.rankExpr,Calculus.parameterExpr,Calculus.cacheExpr,Calculus.zeroExpr,
    CounterExpr.evalModel,ModelSyntax.inputs,Matrix.vecHead,Matrix.vecTail,Function.comp_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_succ,model_zero,
    OpenTuring.Calculus.BinaryImplication.NativePA.atom_wrap,
    OpenTuring.Calculus.BinaryImplication.NativePA.imp_wrap]
  rfl

theorem value_composition (a b c : V) :
    ModelSyntax.value .composition (wrap a) (wrap b) (wrap c) =
      wrap (I (I (I (I 1 b) a) c) (I (I b (H c)) (I a c))) := by
  simp only [ModelSyntax.value,Calculus.expression,Calculus.headerExpr,
    ModelSyntax.eval_atomExpr (pam_models_PA (M := V)),ModelSyntax.eval_impExpr (pam_models_PA (M := V)),
    ModelSyntax.eval_successorExpr (pam_models_PA (M := V)),
    Calculus.rankExpr,Calculus.parameterExpr,Calculus.cacheExpr,Calculus.zeroExpr,
    CounterExpr.evalModel,ModelSyntax.inputs,Matrix.vecHead,Matrix.vecTail,Function.comp_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_succ,model_zero]
  have one : succA (PAM V) (wrap (0 : V)) = wrap (1 : V) := by
    apply PAM.ext
    exact zero_add 1
  rw [one]
  simp only [OpenTuring.Calculus.BinaryImplication.NativePA.atom_wrap,
    OpenTuring.Calculus.BinaryImplication.NativePA.imp_wrap]
  rfl

theorem value_transitivity (a b c : V) :
    ModelSyntax.value .transitivity (wrap a) (wrap b) (wrap c) =
      wrap (E (I a b) (E (I a c) (I b c))) := by
  simp only [ModelSyntax.value,Calculus.expression,Calculus.headerExpr,
    ModelSyntax.eval_atomExpr (pam_models_PA (M := V)),ModelSyntax.eval_impExpr (pam_models_PA (M := V)),
    Calculus.rankExpr,Calculus.parameterExpr,Calculus.cacheExpr,Calculus.zeroExpr,
    CounterExpr.evalModel,ModelSyntax.inputs,Matrix.vecHead,Matrix.vecTail,Function.comp_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_succ,model_zero,
    OpenTuring.Calculus.BinaryImplication.NativePA.atom_wrap,
    OpenTuring.Calculus.BinaryImplication.NativePA.imp_wrap]
  rfl

theorem generated_zero : Generated (0 : V) := ModelProofs.generated_zero (pam_models_PA (M := V))

theorem generated_mp {a b : V} (conditional : Generated (E a b)) (antecedent : Generated a) : Generated b := by
  apply ModelProofs.generated_mp (pam_models_PA (M := V)) (antecedent := antecedent)
  exact (OpenTuring.Calculus.BinaryImplication.NativePA.imp_wrap a b).symm ▸ conditional

theorem rel_konst (a : V) {c : V} (positive : 0 < c) : Rel (I (I 0 (H c)) a) c := by
  have row := ModelProofs.generated_row (pam_models_PA (M := V)) .konst (wrap a) (wrap 0) (wrap c)
    ⟨model_positive positive,by intro impossible; cases impossible⟩
  rw [value_konst] at row
  exact row

theorem rel_fork {a b c : V} (positive : 0 < c) (one : Rel a b) (two : Rel a c) : Rel b c := by
  have row := ModelProofs.generated_row (pam_models_PA (M := V)) .transitivity (wrap a) (wrap b) (wrap c)
    ⟨model_positive positive,by intro impossible; cases impossible⟩
  rw [value_transitivity] at row
  exact generated_mp (generated_mp row one) two

theorem rel_refl (x : V) : Rel x x := by
  by_cases empty : x = 0
  · subst x
    simpa only [Rel,I,primitive,OpenTuring.Calculus.BinaryImplication.NativePA.atom_zero] using
      (generated_zero (V := V))
  · have positive : 0 < x := lt_of_le_of_ne (Arithmetic.zero_le x) (Ne.symm empty)
    exact rel_fork positive (rel_konst 0 positive) (rel_konst 0 positive)

theorem rel_apply {x y z : V} (positive : 0 < z) (same : Rel x y) : Rel (I x z) (I y z) := by
  have row := ModelProofs.generated_row (pam_models_PA (M := V)) .congruence (wrap x) (wrap y) (wrap z)
    ⟨model_positive positive,by intro impossible; cases impossible⟩
  rw [value_congruence] at row
  exact generated_mp row same

instance ordinaryRows : RowAlgebra.OrdinaryRows (primitive (V := V)) (fun x => 0 < x) Rel where
  one_positive := Arithmetic.zero_lt_one
  app_left := OpenTuring.Calculus.BinaryImplication.NativePA.atom_positive_left
  app_right := OpenTuring.Calculus.BinaryImplication.NativePA.atom_positive_right
  imp_positive := OpenTuring.Calculus.BinaryImplication.NativePA.imp_positive
  reflexivity := rel_refl
  fork _ _ _ := rel_fork
  apply _ _ _ := rel_apply
  constant a _ := rel_konst a
  tester a b c positive same := by
    have row := ModelProofs.generated_row (pam_models_PA (M := V)) .tester (wrap a) (wrap b) (wrap c)
      ⟨model_positive positive,by intro impossible; cases impossible⟩
    rw [value_tester] at row
    exact generated_mp row same
  lens x y f positive := by
    have row := ModelProofs.generated_row (pam_models_PA (M := V)) .extensional (wrap f) (wrap y) (wrap x)
      ⟨model_positive positive,by intro impossible; cases impossible⟩
    rw [value_extensional] at row
    exact row
  composition c b x positive := by
    have row := ModelProofs.generated_row (pam_models_PA (M := V)) .composition (wrap b) (wrap c) (wrap x)
      ⟨model_positive positive,by intro impossible; cases impossible⟩
    rw [value_composition] at row
    exact row

theorem generated_definable : ℒₒᵣ-predicate (Generated : V → Prop) :=
  definable_raw (ModelProofs.generated_defined (pam_models_PA (M := V)))

theorem rel_definable : ℒₒᵣ-relation (Rel : V → V → Prop) := by
  let _ := generated_definable (V := V)
  have graph : FFL.FirstOrder.DefinedFunction₂ (I : V → V → V)
      OpenTuring.Calculus.BinaryImplication.NativePA.atomDef.val :=
    ⟨OpenTuring.Calculus.BinaryImplication.NativePA.atom_defined.df⟩
  exact FFL.FirstOrder.Language.DefinablePred.comp graph.to_definable

theorem generated_two_iff :
    ModelProofs.Generated (ofNatA (PAM V) 2) ↔ Generated (2 : V) := by
  have same : ofNatA (PAM V) 2 = wrap (2 : V) := by
    apply PAM.ext
    simp only [ofNatA_pam,Nat.cast_ofNat,raw_two,wrap_raw]
  rw [same]
  rfl

theorem rel_zero_one_iff : Rel (0 : V) 1 ↔ Generated (2 : V) := by
  simp only [Rel,I,primitive,OpenTuring.Calculus.BinaryImplication.NativePA.atom_zero_one]

end NFCS149.Interpretation.InternalNumerical
