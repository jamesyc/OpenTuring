module
public import NFCS149.Interpretation.InternalNumericalAlgebra
public import OpenTuring.Calculus.Applicative.FirstOrder.ReadbackModels
public import OpenTuring.Calculus.Applicative.FirstOrder.RowReadback

/-! The optional seventh row in every arithmetic model. The two raw zero
arguments are replaced using only the ordinary row algebra. This proves the
readback laws for the actual numerical presentation, with no standardness
restriction on the row parameters or proof codes. -/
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
local infixl:70 " ⋆ " => I

abbrev Eqn (x y : V) : Prop := RowAlgebra.Eqn primitive (fun x => 0 < x) Rel x y
noncomputable def diagonal (f : V) := E f f
noncomputable def initial (f : V) := f ⋆ (diagonal f ⋆ B)
noncomputable def read (f x : V) := f ⋆ H x
noncomputable def project (f x : V) := f ⋆ (x ⋆ f ⋆ B)
noncomputable def sampled (f : V) := read f (project f (read f (initial f)))
noncomputable def csFirst (f : V) := H (f ⋆ (diagonal f ⋆ 0))
noncomputable def csSecond (f : V) := H (f ⋆ (f ⋆ csFirst f ⋆ f ⋆ 0))
noncomputable def csLeft (f x : V) := csFirst f ⋆ (f ⋆ csSecond f) ⋆ (f ⋆ x)
noncomputable def csRight (f x : V) := diagonal f ⋆ H x

theorem value_cantorian (a b c : V) :
    ModelSyntax.value .cantorian (wrap a) (wrap b) (wrap c) = wrap (I (csLeft a c) (csRight a c)) := by
  simp only [ModelSyntax.value,Calculus.expression,Calculus.csFirstExpr,Calculus.csSecondExpr,
    Calculus.csDiagonalExpr,Calculus.headerExpr,
    ModelSyntax.eval_atomExpr (pam_models_PA (M := V)),ModelSyntax.eval_impExpr (pam_models_PA (M := V)),
    Calculus.rankExpr,Calculus.cacheExpr,Calculus.zeroExpr,
    CounterExpr.evalModel,ModelSyntax.inputs,Matrix.vecHead,Matrix.vecTail,Function.comp_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_succ,model_zero,
    OpenTuring.Calculus.BinaryImplication.NativePA.atom_wrap,
    OpenTuring.Calculus.BinaryImplication.NativePA.imp_wrap]
  rfl

private theorem raw_diagonal : RowAlgebra.RawDiagonal primitive (fun x : V => 0 < x) Rel := by
  intro f x hf hx
  have row := ModelProofs.generated_row (pam_models_PA (M := V)) .cantorian (wrap f) (wrap 0) (wrap x)
    ⟨model_positive hx,fun _ => model_positive hf⟩
  rw [value_cantorian] at row
  exact row

theorem cantorian_row {f x : V} (hf : 0 < f) (hx : 0 < x) :
    Eqn (D (initial f) (sampled f) ⋆ (f ⋆ x)) (diagonal f ⋆ H x) :=
  RowAlgebra.diagonal_eqn raw_diagonal hf hx

theorem readback_laws : FirstOrder.ReadbackLaws (presentation (V := V)).positiveOperations
    (fun x y => Rel x.val y.val) :=
  RowAlgebra.readback_laws (raw_diagonal (V := V))

end NFCS149.Interpretation.InternalNumerical
