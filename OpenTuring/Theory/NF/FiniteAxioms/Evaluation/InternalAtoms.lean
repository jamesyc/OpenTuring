module
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.InternalEvaluation
public import OpenTuring.Encoding.Pairing.Square.Tags

/-! Actual atom truth in one fixed typed environment. Equality compares two
values at the same position. Membership compares a value at k with one at
k+1 and is false when that next position is absent. Nondecodable codes are
false by the existential definition. All witnesses range over the host's
full arithmetic omega. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.Evaluation.InternalAtoms
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder
open OpenTuring.OmegaInterpretation (arithmeticTranslation projectOmega model_mem_omega)
open OpenTuring.SetTheory.Recursion
open OpenTuring.Encoding.Pairing.Square
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "N" => arithmeticTranslation.Model V
attribute [local irreducible] arithmeticTranslation

noncomputable def memberCode (first second : V) : V :=
  (Tags.evenCode (projectOmega first) (projectOmega second)).val

noncomputable def equalCode (first second : V) : V :=
  (Tags.oddCode (projectOmega first) (projectOmega second)).val

theorem memberCode_defined : ℒₛₑₜ-function₂[V] memberCode :=
  Omega.liftFunction_defined (f := fun inputs : Fin 2 → N => Tags.evenCode (inputs 0) (inputs 1))
    (Omega.arithmetic_definable Tags.evenCode_defined)

theorem equalCode_defined : ℒₛₑₜ-function₂[V] equalCode :=
  Omega.liftFunction_defined (f := fun inputs : Fin 2 → N => Tags.oddCode (inputs 0) (inputs 1))
    (Omega.arithmetic_definable Tags.oddCode_defined)

@[simp] theorem memberCode_value (first second : N) : memberCode first.val second.val = (Tags.evenCode first second).val := by
  simp only [memberCode,Omega.project_value]

@[simp] theorem equalCode_value (first second : N) : equalCode first.val second.val = (Tags.oddCode first second).val := by
  simp only [equalCode,Omega.project_value]

def memberHolds (localAlgebra : LocalEvaluation.LocalAlgebra V) (membership : V → V → V → V → Prop)
    (first second placement code position : V) : Prop :=
  code = memberCode first second ∧ position ∈ lh placement ∧ NaturalOffsets.shift 1 position ∈ lh placement ∧
    membership (znth placement position) (znth placement (NaturalOffsets.shift 1 position))
      (InternalEvaluation.eval localAlgebra placement first position)
      (InternalEvaluation.eval localAlgebra placement second (NaturalOffsets.shift 1 position))

def equalHolds (localAlgebra : LocalEvaluation.LocalAlgebra V)
    (first second placement code position : V) : Prop :=
  code = equalCode first second ∧ position ∈ lh placement ∧
    InternalEvaluation.eval localAlgebra placement first position = InternalEvaluation.eval localAlgebra placement second position

def truth (localAlgebra : LocalEvaluation.LocalAlgebra V) (membership : V → V → V → V → Prop)
    (placement code position : V) : Prop :=
  (∃ first second : N, memberHolds localAlgebra membership first.val second.val placement code position) ∨
    (∃ first second : N, equalHolds localAlgebra first.val second.val placement code position)

theorem memberHolds_defined (localAlgebra : LocalEvaluation.LocalAlgebra V)
    (membership : V → V → V → V → Prop) (membershipDefined : ℒₛₑₜ-relation₄[V] membership) :
    ℒₛₑₜ-relation₅[V] (memberHolds localAlgebra membership) := by
  unfold memberHolds
  apply Language.Definable.and
    (Language.DefinableRel.comp (Language.DefinableFunction.projection 3)
      (Language.DefinableFunction₂.comp (hF := memberCode_defined)
        (Language.DefinableFunction.projection 0) (Language.DefinableFunction.projection 1)))
  apply Language.Definable.and
    (Language.DefinableRel.comp (hP := Language.Definable.mem)
      (Language.DefinableFunction₁.comp (F := lh) (Language.DefinableFunction.projection 2))
      (Language.DefinableFunction.projection 4))
  apply Language.Definable.and
    (Language.DefinableRel.comp (hP := Language.Definable.mem)
      (Language.DefinableFunction₁.comp (F := lh) (Language.DefinableFunction.projection 2))
      (Language.DefinableFunction₁.comp (hF := NaturalOffsets.shift_defined 1) (Language.DefinableFunction.projection 4)))
  exact Language.DefinableRel₄.comp (hP := membershipDefined)
    (Language.DefinableFunction₂.comp (F := znth) (Language.DefinableFunction.projection 2)
      (Language.DefinableFunction.projection 4))
    (Language.DefinableFunction₂.comp (F := znth) (Language.DefinableFunction.projection 2)
      (Language.DefinableFunction₁.comp (hF := NaturalOffsets.shift_defined 1) (Language.DefinableFunction.projection 4)))
    (Language.DefinableFunction₃.comp (hF := InternalEvaluation.eval_defined localAlgebra)
      (Language.DefinableFunction.projection 2) (Language.DefinableFunction.projection 0) (Language.DefinableFunction.projection 4))
    (Language.DefinableFunction₃.comp (hF := InternalEvaluation.eval_defined localAlgebra)
      (Language.DefinableFunction.projection 2) (Language.DefinableFunction.projection 1)
      (Language.DefinableFunction₁.comp (hF := NaturalOffsets.shift_defined 1) (Language.DefinableFunction.projection 4)))

theorem equalHolds_defined (localAlgebra : LocalEvaluation.LocalAlgebra V) :
    ℒₛₑₜ-relation₅[V] (equalHolds localAlgebra) := by
  unfold equalHolds
  apply Language.Definable.and
    (Language.DefinableRel.comp (Language.DefinableFunction.projection 3)
      (Language.DefinableFunction₂.comp (hF := equalCode_defined)
        (Language.DefinableFunction.projection 0) (Language.DefinableFunction.projection 1)))
  apply Language.Definable.and
    (Language.DefinableRel.comp (hP := Language.Definable.mem)
      (Language.DefinableFunction₁.comp (F := lh) (Language.DefinableFunction.projection 2))
      (Language.DefinableFunction.projection 4))
  exact Language.DefinableRel.comp
    (Language.DefinableFunction₃.comp (hF := InternalEvaluation.eval_defined localAlgebra)
      (Language.DefinableFunction.projection 2) (Language.DefinableFunction.projection 0) (Language.DefinableFunction.projection 4))
    (Language.DefinableFunction₃.comp (hF := InternalEvaluation.eval_defined localAlgebra)
      (Language.DefinableFunction.projection 2) (Language.DefinableFunction.projection 1) (Language.DefinableFunction.projection 4))

theorem truth_defined (localAlgebra : LocalEvaluation.LocalAlgebra V)
    (membership : V → V → V → V → Prop) (membershipDefined : ℒₛₑₜ-relation₄[V] membership) :
    ℒₛₑₜ-relation₃[V] (truth localAlgebra membership) := by
  unfold truth
  apply Language.Definable.or
  · apply Omega.exists_defined
    apply Omega.exists_defined
    exact Language.DefinableRel₅.comp (hP := memberHolds_defined localAlgebra membership membershipDefined)
      (Language.DefinableFunction₁.comp (hF := Omega.projection_defined) (Language.DefinableFunction.projection 1))
      (Language.DefinableFunction₁.comp (hF := Omega.projection_defined) (Language.DefinableFunction.projection 0))
      (Language.DefinableFunction.projection 2) (Language.DefinableFunction.projection 3)
      (Language.DefinableFunction.projection 4)
  · apply Omega.exists_defined
    apply Omega.exists_defined
    exact Language.DefinableRel₅.comp (hP := equalHolds_defined localAlgebra)
      (Language.DefinableFunction₁.comp (hF := Omega.projection_defined) (Language.DefinableFunction.projection 1))
      (Language.DefinableFunction₁.comp (hF := Omega.projection_defined) (Language.DefinableFunction.projection 0))
      (Language.DefinableFunction.projection 2) (Language.DefinableFunction.projection 3)
      (Language.DefinableFunction.projection 4)

theorem truth_member (localAlgebra : LocalEvaluation.LocalAlgebra V)
    (membership : V → V → V → V → Prop) (placement position : V) (first second : N) :
    truth localAlgebra membership placement (Tags.evenCode first second).val position ↔
      position ∈ lh placement ∧ NaturalOffsets.shift 1 position ∈ lh placement ∧
        membership (znth placement position) (znth placement (NaturalOffsets.shift 1 position))
          (InternalEvaluation.eval localAlgebra placement first.val position)
          (InternalEvaluation.eval localAlgebra placement second.val (NaturalOffsets.shift 1 position)) := by
  constructor
  · rintro (⟨left,right,same,inside,next,holds⟩ | ⟨left,right,same,_,_⟩)
    · rw [memberCode_value] at same
      obtain ⟨rfl,rfl⟩ := Tags.evenCode_inj.mp (DirectTranslation.Model.ext same)
      exact ⟨inside,next,holds⟩
    · rw [equalCode_value] at same
      exact False.elim (Tags.evenCode_ne_oddCode first second left right (DirectTranslation.Model.ext same))
  · rintro ⟨inside,next,holds⟩
    exact .inl ⟨first,second,by rw [memberCode_value],inside,next,holds⟩

theorem truth_equal (localAlgebra : LocalEvaluation.LocalAlgebra V)
    (membership : V → V → V → V → Prop) (placement position : V) (first second : N) :
    truth localAlgebra membership placement (Tags.oddCode first second).val position ↔
      position ∈ lh placement ∧
        InternalEvaluation.eval localAlgebra placement first.val position = InternalEvaluation.eval localAlgebra placement second.val position := by
  constructor
  · rintro (⟨left,right,same,_,_,_⟩ | ⟨left,right,same,inside,holds⟩)
    · rw [memberCode_value] at same
      exact False.elim (Tags.evenCode_ne_oddCode left right first second (DirectTranslation.Model.ext same).symm)
    · rw [equalCode_value] at same
      obtain ⟨rfl,rfl⟩ := Tags.oddCode_inj.mp (DirectTranslation.Model.ext same)
      exact ⟨inside,holds⟩
  · rintro ⟨inside,holds⟩
    exact .inr ⟨first,second,by rw [equalCode_value],inside,holds⟩

theorem truth_natural (localAlgebra : LocalEvaluation.LocalAlgebra V)
    (membership : V → V → V → V → Prop) {placement code position : V}
    (holds : truth localAlgebra membership placement code position) : code ∈ (ω : V) := by
  rcases holds with ⟨first,second,same,_,_,_⟩ | ⟨first,second,same,_,_⟩
  · rw [same,memberCode_value]
    exact model_mem_omega _
  · rw [same,equalCode_value]
    exact model_mem_omega _

end OpenTuring.Theory.NF.FiniteAxioms.Evaluation.InternalAtoms
