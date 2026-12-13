module
public import OpenTuring.Calculus.GuardedEquations.Search.Model.CodedTermSyntax
public import OpenTuring.Calculus.RelationEquations.Guarded.Signature

open OpenTuring.Arithmetic.CodedVector (appendVector)
@[expose] public section

namespace OpenTuring.Equational.SearchProgram

open OpenTuring.Calculus.RelationEquations
open OpenTuring.Calculus.RelationEquations.Guarded.Templates (Pattern)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Interpret the fixed templates on arithmetically coded ground words. -/
noncomputable def modelTemplate (values : M) : Pattern → M
  | .capture i => values.[(i.val : M)]
  | .constant tag => modelApplication (tag : M) []
  | .unary tag t => modelApplication (tag : M) [modelTemplate values t]
  | .binary tag t u => modelApplication (tag : M) [modelTemplate values t,modelTemplate values u]

theorem modelTemplate_definable (p : Pattern) : 𝚺ᴬ₁-Function₁ (fun v : M => modelTemplate v p) := by
  induction p with
  | capture slot =>
    simp only [modelTemplate]
    definability
  | constant tag =>
    simp only [modelTemplate]
    definability
  | unary tag p ih =>
    simp only [modelTemplate,modelApplication,joinVectors,Arithmetic.CodedVector.appendVector_empty_suffix]
    definability
  | binary tag p q ip iq =>
    simp only [modelTemplate,modelApplication,joinVectors,Arithmetic.CodedVector.appendVector_empty_suffix]
    definability

noncomputable def contextWord (front word rest : M) : M :=
  appendVector front (appendVector word rest)

theorem contextWord_definable : 𝚺ᴬ₁-Function₃ (contextWord (M := M)) := by
  unfold contextWord
  definability

end OpenTuring.Equational.SearchProgram
