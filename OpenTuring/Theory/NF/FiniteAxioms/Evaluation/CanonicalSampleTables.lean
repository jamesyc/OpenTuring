module
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CanonicalIndices
public import OpenTuring.SetTheory.Order.CanonicalAdmission
public import OpenTuring.SetTheory.Classes.OrdinalSampleEnumerations
public import OpenTuring.SetTheory.Classes.TransitiveClassHomogeneity

/-! Actual second-color graphs on represented ordinal samples. Their
entries retain the canonical index of each bounded evaluated member.
The ambient homogeneity adapter reads inner-model graphs directly, without
requiring the homogeneous ambient sets to belong to the inner model. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CanonicalIndices
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Recursion OpenTuring.SetTheory.Graphs
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Classes
open OpenTuring.Calculus.RelationEquations OpenTuring.SquareRepresentation

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def sampleTable (order : DefinableGlobalWellOrder V)
    (localAlgebra : LocalEvaluation.LocalAlgebra V) (members : V → V → V → V)
    (membersDefined : ℒₛₑₜ-function₃[V] members) (length sample cutoff center : V) : V :=
  table order localAlgebra members membersDefined (OrdinalSample.enumerate order length sample) cutoff center

theorem sampleTable_defined (order : DefinableGlobalWellOrder V)
    (localAlgebra : LocalEvaluation.LocalAlgebra V) (members : V → V → V → V)
    (membersDefined : ℒₛₑₜ-function₃[V] members) :
    ℒₛₑₜ-function₄[V] (sampleTable order localAlgebra members membersDefined) :=
  Language.DefinableFunction₃.comp (hF := table_defined order localAlgebra members membersDefined)
    (Language.DefinableFunction₂.comp (hF := OrdinalSample.enumerate_defined order)
      (Language.DefinableFunction.projection 0) (Language.DefinableFunction.projection 1))
    (Language.DefinableFunction.projection 2) (Language.DefinableFunction.projection 3)

theorem sampleTable_eq (order : DefinableGlobalWellOrder V)
    (localAlgebra : LocalEvaluation.LocalAlgebra V) (members : V → V → V → V)
    (membersDefined : ℒₛₑₜ-function₃[V] members) {length sample cutoff center placement : V}
    (enumeration : OrdinalSample.Enumerates length sample placement) :
    sampleTable order localAlgebra members membersDefined length sample cutoff center =
      table order localAlgebra members membersDefined placement cutoff center := by
  unfold sampleTable
  rw [OrdinalSample.enumerate_eq order enumeration]

theorem sampleTable_sample_defined (order : DefinableGlobalWellOrder V)
    (localAlgebra : LocalEvaluation.LocalAlgebra V) (members : V → V → V → V)
    (membersDefined : ℒₛₑₜ-function₃[V] members) (length cutoff center : V) :
    ℒₛₑₜ-function₁[V] (fun sample => sampleTable order localAlgebra members membersDefined length sample cutoff center) :=
  Language.DefinableFunction₄.comp (hF := sampleTable_defined order localAlgebra members membersDefined)
    (Language.DefinableFunction.const length) (Language.DefinableFunction.projection 0)
    (Language.DefinableFunction.const cutoff) (Language.DefinableFunction.const center)

noncomputable def sampleTableGraph (order : DefinableGlobalWellOrder V)
    (localAlgebra : LocalEvaluation.LocalAlgebra V) (members : V → V → V → V)
    (membersDefined : ℒₛₑₜ-function₃[V] members) (samples length cutoff center : V) : V :=
  functionGraphOver samples
    (fun sample => sampleTable order localAlgebra members membersDefined length sample cutoff center)
    (sampleTable_sample_defined order localAlgebra members membersDefined length cutoff center)

theorem sampleTableGraph_isFunction (order : DefinableGlobalWellOrder V)
    (localAlgebra : LocalEvaluation.LocalAlgebra V) (members : V → V → V → V)
    (membersDefined : ℒₛₑₜ-function₃[V] members) (samples length cutoff center : V) :
    IsFunction (sampleTableGraph order localAlgebra members membersDefined samples length cutoff center) :=
  functionGraphOver_isFunction _ _ _

theorem sampleTableGraph_entry (order : DefinableGlobalWellOrder V)
    (localAlgebra : LocalEvaluation.LocalAlgebra V) (members : V → V → V → V)
    (membersDefined : ℒₛₑₜ-function₃[V] members) {samples length cutoff center sample : V}
    (inside : sample ∈ samples) :
    (⟨sample,sampleTable order localAlgebra members membersDefined length sample cutoff center⟩ₖ : V) ∈
      sampleTableGraph order localAlgebra members membersDefined samples length cutoff center :=
  (functionGraphOver_apply ..).mpr ⟨inside,rfl⟩

theorem named_index_of_bound_agreement {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order)
    (localAlgebra : LocalEvaluation.LocalAlgebra V) (members : V → V → V → V)
    (membersDefined : ℒₛₑₜ-function₃[V] members) {left right cutoff center other level term setTerm : V}
    (same : ∀ entry ∈ CanonicalAdmission.bound ladder cutoff level,
      entry ∈ table order localAlgebra members membersDefined left cutoff center ↔
        entry ∈ table order localAlgebra members membersDefined right cutoff other)
    (termIn : term ∈ cutoff) (setIn : setTerm ∈ cutoff)
    (inside : InternalEvaluation.eval localAlgebra left term center ∈ memberSet localAlgebra members left setTerm center)
    (admittedIndex : CanonicalEnumeration.index order (memberSet localAlgebra members left setTerm center)
      (InternalEvaluation.eval localAlgebra left term center) ∈ CanonicalAdmission.indexBound ladder level) :
    InternalEvaluation.eval localAlgebra right term other ∈ memberSet localAlgebra members right setTerm other ∧
      CanonicalEnumeration.index order (memberSet localAlgebra members right setTerm other)
        (InternalEvaluation.eval localAlgebra right term other) =
      CanonicalEnumeration.index order (memberSet localAlgebra members left setTerm center)
        (InternalEvaluation.eval localAlgebra left term center) := by
  have result := CanonicalAdmission.named_index_of_agreement ladder (data localAlgebra members membersDefined)
    same termIn setIn
    (by simpa only [data,kpair.π₁_kpair,kpair.π₂_kpair] using inside)
    (by simpa only [data,kpair.π₁_kpair,kpair.π₂_kpair] using admittedIndex)
  simpa only [data,kpair.π₁_kpair,kpair.π₂_kpair] using result

section Transitive
variable {A : Type u} {M : Algebra A} (context : SquareContext M V)
variable (readsMembership : ∀ x y : V, context.mem x y ↔ x ∈ y)
include readsMembership
variable {P : V → Prop} [TransitiveClass P] [Nonempty (Subtype P)] [(Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "Point" => Subtype P

theorem tables_agree_of_outer_homogeneous {order : DefinableGlobalWellOrder Point}
    (ladder : ClosedLadder order) (localAlgebra : LocalEvaluation.LocalAlgebra Point)
    (members : Point → Point → Point → Point) (membersDefined : ℒₛₑₜ-function₃[Point] members)
    {admission : A} {samples length cutoff center level left right leftPlacement rightPlacement : Point}
    {homogeneous : V}
    (admissionReading : ∀ entry : Point, context.square.rel admission level.val entry.val ↔
      entry ∈ CanonicalAdmission.bound ladder cutoff level)
    (constant : context.AdmittedHomogeneity admission length.val level.val
      (sampleTableGraph order localAlgebra members membersDefined samples length cutoff center).val homogeneous)
    (leftInside : left ∈ samples) (rightInside : right ∈ samples)
    (leftSub : OpenTuring.SetTheory.Membership.Subset context.mem left.val homogeneous)
    (rightSub : OpenTuring.SetTheory.Membership.Subset context.mem right.val homogeneous)
    (leftSize : context.OrderType context.mem left.val length.val)
    (rightSize : context.OrderType context.mem right.val length.val)
    (leftEnumeration : OrdinalSample.Enumerates length left leftPlacement)
    (rightEnumeration : OrdinalSample.Enumerates length right rightPlacement) :
    ∀ entry ∈ CanonicalAdmission.bound ladder cutoff level,
      entry ∈ table order localAlgebra members membersDefined leftPlacement cutoff center ↔
        entry ∈ table order localAlgebra members membersDefined rightPlacement cutoff center := by
  intro entry admitted
  have same := context.transitiveClass_admittedHomogeneity_entries readsMembership constant
    leftSub rightSub leftSize rightSize
    (sampleTableGraph_entry order localAlgebra members membersDefined leftInside)
    (sampleTableGraph_entry order localAlgebra members membersDefined rightInside)
    entry ((admissionReading entry).mpr admitted)
  simpa only [sampleTable_eq order localAlgebra members membersDefined leftEnumeration,
    sampleTable_eq order localAlgebra members membersDefined rightEnumeration] using same

end Transitive
end OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CanonicalIndices
