module
public import OpenTuring.Calculus.GuardedEquations.Search.Model.CodedTemplate
public import OpenTuring.Calculus.RelationEquations.Guarded.Algebra

open OpenTuring.Arithmetic.CodedVector (appendVector appendVector_assoc appendVector_cons appendVector_empty_suffix appendVector_nil)
@[expose] public section

namespace OpenTuring.Equational.SearchProgram

open OpenTuring.Calculus.RelationEquations
open OpenTuring.Arithmetic.Machine.SourceWords
open OpenTuring.Calculus.RelationEquations.Guarded.Templates (Pattern)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem joinVectors_append (a b : List M) :
    joinVectors (a ++ b) = appendVector (joinVectors a) (joinVectors b) := by
  induction a with
  | nil => simp [joinVectors]
  | cons x xs ih => simp [joinVectors,ih,appendVector_assoc]

/-- A word equivalence stable under arbitrary surrounding words. The quotient
algebra depends only on these laws, independently of how substitutions are read. -/
structure WordCongruence (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] extends Setoid M where
  context : ∀ {x y}, r x y → ∀ a b, r (contextWord a x b) (contextWord a y b)

namespace WordCongruence
variable (C : WordCongruence M)

abbrev ModelClass := Quotient C.toSetoid

def modelClass (t : M) : C.ModelClass := Quotient.mk _ t

theorem modelClass_eq {a b : M} : C.modelClass a = C.modelClass b ↔ C.r a b :=
  ⟨Quotient.exact,Quotient.sound (s := C.toSetoid)⟩

noncomputable def modelRep (t : C.ModelClass) : M :=
  Classical.choose (Quotient.exists_rep t)

@[simp] theorem modelClass_rep (t : C.ModelClass) : C.modelClass (C.modelRep t) = t :=
  Classical.choose_spec (Quotient.exists_rep t)

theorem modelApplication_congr (tag : M) {a b : List M} (same : List.Forall₂ C.r a b) :
    C.r (modelApplication tag a) (modelApplication tag b) := by
  have length_eq := same.length_eq
  have joined : ∀ {a b : List M}, List.Forall₂ C.r a b →
      C.r (joinVectors a) (joinVectors b) := by
    intro a b related
    induction related with
    | nil => exact C.iseqv.refl _
    | @cons x y xs ys hd tl ih =>
      change C.r (appendVector x (joinVectors xs)) (appendVector y (joinVectors ys))
      have left := C.context hd 0 (joinVectors xs)
      have right := C.context ih y 0
      simp only [contextWord,appendVector_nil,appendVector_empty_suffix] at left right
      exact C.iseqv.trans left right
  unfold modelApplication
  rw [length_eq]
  have inner := C.context (joined same) (?[⟪(b.length : M),tag⟫]) 0
  simpa only [contextWord,appendVector_empty_suffix,appendVector_cons,appendVector_nil] using inner

noncomputable def quotientApply (tag : Nat) (args : List (C.ModelClass)) : C.ModelClass :=
  C.modelClass (modelApplication (tag : M) (args.map C.modelRep))

theorem quotientApply_class (tag : Nat) (args : List M) :
    C.quotientApply tag (args.map C.modelClass) = C.modelClass (modelApplication (tag : M) args) := by
  apply (C.modelClass_eq).mpr
  apply C.modelApplication_congr
  induction args with
  | nil => exact .nil
  | cons h t ih =>
    exact .cons ((C.modelClass_eq).mp (C.modelClass_rep (C.modelClass h))) ih

noncomputable def modelAlgebra : NativeAlgebra C.ModelClass :=
  .ofOperation C.quotientApply

theorem modelAlgebra_operation (tag : Nat) (args : List C.ModelClass) :
    C.modelAlgebra.operation tag args = C.quotientApply tag args :=
  NativeAlgebra.operation_ofOperation _ _ _

def ModelSafe (x : C.ModelClass) : Prop :=
  ∃ t : M, ClosedVector 3 t ∧ C.modelClass t = x

def ModelClosed (x : C.ModelClass) : Prop :=
  ∃ t : M, ClosedVector 0 t ∧ C.modelClass t = x

theorem modelSafe_of_closed {a : M} (guard : ClosedVector 3 a) : C.ModelSafe (C.modelClass a) :=
  ⟨a,guard,rfl⟩

abbrev ClosedClass :=
  {x : C.ModelClass // C.ModelClosed x}

def closedClass (t : M) (good : ClosedVector 0 t) : C.ClosedClass :=
  ⟨C.modelClass t,t,good,rfl⟩

noncomputable def closedRep (x : C.ClosedClass) : M := Classical.choose x.property

theorem closedRep_valid (x : C.ClosedClass) : ClosedVector 0 (C.closedRep x) :=
  (Classical.choose_spec x.property).1

@[simp] theorem closedRep_class (x : C.ClosedClass) : C.modelClass (C.closedRep x) = x.val :=
  (Classical.choose_spec x.property).2

noncomputable def closedApply (tag : Nat) (args : List (C.ClosedClass)) : C.ClosedClass :=
  C.closedClass (modelApplication (tag : M) (args.map C.closedRep))
    (closed_application 0 _ _ (Arithmetic.zero_le _) (by
      intro w member
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp member
      exact C.closedRep_valid x))

theorem closedApply_value (tag : Nat) (args : List (C.ClosedClass)) :
    (C.closedApply tag args).val = C.quotientApply tag (args.map Subtype.val) := by
  rw [show args.map Subtype.val = (args.map C.closedRep).map C.modelClass from by simp [List.map_map]]
  exact (C.quotientApply_class _ _).symm

noncomputable def modelClosedAlgebra : NativeAlgebra C.ClosedClass :=
  .ofOperation C.closedApply

theorem closedAlgebra_operation (tag : Nat) (args : List C.ClosedClass) :
    C.modelClosedAlgebra.operation tag args = C.closedApply tag args :=
  NativeAlgebra.operation_ofOperation _ _ _

theorem closedAlgebra_eval (v : Fin 4 → C.ClosedClass) (p : Pattern) :
    (C.modelClosedAlgebra.eval v p).val = C.modelAlgebra.eval (Subtype.val ∘ v) p := by
  induction p with
  | capture => rfl
  | constant => simp only [NativeAlgebra.eval,C.closedAlgebra_operation,C.modelAlgebra_operation,
      C.closedApply_value,List.map_nil]
  | unary _ _ ih => simp only [NativeAlgebra.eval,C.closedAlgebra_operation,C.modelAlgebra_operation,
      C.closedApply_value,List.map_cons,List.map_nil,ih]
  | binary _ _ _ ih₁ ih₂ => simp only [NativeAlgebra.eval,C.closedAlgebra_operation,C.modelAlgebra_operation,
      C.closedApply_value,List.map_cons,List.map_nil,ih₁,ih₂]

theorem modelAlgebra_eval (values : M) (p : Pattern) :
    C.modelAlgebra.eval (fun i => C.modelClass values.[(i.val : M)]) p =
      C.modelClass (modelTemplate values p) := by
  induction p with
  | capture => rfl
  | constant tag =>
    rw [NativeAlgebra.eval,C.modelAlgebra_operation,modelTemplate]
    exact C.quotientApply_class tag []
  | unary tag _ ih =>
    rw [NativeAlgebra.eval,C.modelAlgebra_operation,ih,modelTemplate]
    exact C.quotientApply_class tag [_]
  | binary tag _ _ ih₁ ih₂ =>
    rw [NativeAlgebra.eval,C.modelAlgebra_operation,ih₁,ih₂,modelTemplate]
    exact C.quotientApply_class tag [_,_]

end WordCongruence
end OpenTuring.Equational.SearchProgram
