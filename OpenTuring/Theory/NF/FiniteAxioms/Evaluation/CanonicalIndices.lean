module
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.InternalAtoms
public import OpenTuring.SetTheory.Order.CanonicalIndexTables

/-! The second table for actual bounded term evaluations. Its entry at
(term,setTerm) is present exactly when the first value belongs to the actual
member set of the second value at the next position. The named index is the
canonical enumeration index of that specific member set. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CanonicalIndices
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Recursion OpenTuring.SetTheory.Order

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def memberSet (localAlgebra : LocalEvaluation.LocalAlgebra V)
    (members : V → V → V → V) (placement code position : V) : V :=
  members (znth placement position) (znth placement (NaturalOffsets.shift 1 position))
    (InternalEvaluation.eval localAlgebra placement code (NaturalOffsets.shift 1 position))

theorem memberSet_defined (localAlgebra : LocalEvaluation.LocalAlgebra V)
    (members : V → V → V → V) (membersDefined : ℒₛₑₜ-function₃[V] members) :
    ℒₛₑₜ-function₃[V] (memberSet localAlgebra members) := by
  unfold memberSet
  exact Language.DefinableFunction₃.comp (hF := membersDefined)
    (Language.DefinableFunction₂.comp (F := znth) (Language.DefinableFunction.projection 0)
      (Language.DefinableFunction.projection 2))
    (Language.DefinableFunction₂.comp (F := znth) (Language.DefinableFunction.projection 0)
      (Language.DefinableFunction₁.comp (hF := NaturalOffsets.shift_defined 1) (Language.DefinableFunction.projection 2)))
    (Language.DefinableFunction₃.comp (hF := InternalEvaluation.eval_defined localAlgebra)
      (Language.DefinableFunction.projection 0) (Language.DefinableFunction.projection 1)
      (Language.DefinableFunction₁.comp (hF := NaturalOffsets.shift_defined 1) (Language.DefinableFunction.projection 2)))

noncomputable def data (localAlgebra : LocalEvaluation.LocalAlgebra V)
    (members : V → V → V → V) (membersDefined : ℒₛₑₜ-function₃[V] members) : CanonicalIndexTables.Data V where
  object context code := InternalEvaluation.eval localAlgebra (kpair.π₁ context) code (kpair.π₂ context)
  target context code := memberSet localAlgebra members (kpair.π₁ context) code (kpair.π₂ context)
  object_defined := Language.DefinableFunction₃.comp (hF := InternalEvaluation.eval_defined localAlgebra)
    (by definability) (Language.DefinableFunction.projection 1) (by definability)
  target_defined := Language.DefinableFunction₃.comp (hF := memberSet_defined localAlgebra members membersDefined)
    (by definability) (Language.DefinableFunction.projection 1) (by definability)

noncomputable def table (order : DefinableGlobalWellOrder V) (localAlgebra : LocalEvaluation.LocalAlgebra V)
    (members : V → V → V → V) (membersDefined : ℒₛₑₜ-function₃[V] members)
    (placement cutoff position : V) : V :=
  CanonicalIndexTables.table order (data localAlgebra members membersDefined) (⟨placement,position⟩ₖ : V) cutoff

theorem table_defined (order : DefinableGlobalWellOrder V) (localAlgebra : LocalEvaluation.LocalAlgebra V)
    (members : V → V → V → V) (membersDefined : ℒₛₑₜ-function₃[V] members) :
    ℒₛₑₜ-function₃[V] (table order localAlgebra members membersDefined) :=
  Language.DefinableFunction₂.comp (hF := CanonicalIndexTables.table_defined order (data localAlgebra members membersDefined))
    (by definability) (Language.DefinableFunction.projection 1)

theorem table_entry (order : DefinableGlobalWellOrder V) (localAlgebra : LocalEvaluation.LocalAlgebra V)
    (members : V → V → V → V) (membersDefined : ℒₛₑₜ-function₃[V] members)
    (placement cutoff position term setTerm index : V) :
    (⟨(⟨term,setTerm⟩ₖ : V),index⟩ₖ : V) ∈ table order localAlgebra members membersDefined placement cutoff position ↔
      term ∈ cutoff ∧ setTerm ∈ cutoff ∧
      InternalEvaluation.eval localAlgebra placement term position ∈ memberSet localAlgebra members placement setTerm position ∧
      index = CanonicalEnumeration.index order (memberSet localAlgebra members placement setTerm position)
        (InternalEvaluation.eval localAlgebra placement term position) := by
  simpa only [table,data,kpair.π₁_kpair,kpair.π₂_kpair] using
    CanonicalIndexTables.table_entry order (data localAlgebra members membersDefined)
      (⟨placement,position⟩ₖ : V) cutoff term setTerm index

theorem named_index_of_admitted_eq (order : DefinableGlobalWellOrder V) (localAlgebra : LocalEvaluation.LocalAlgebra V)
    (members : V → V → V → V) (membersDefined : ℒₛₑₜ-function₃[V] members)
    {left right cutoff center other bound term setTerm : V}
    (same : CanonicalIndexTables.admitted bound (table order localAlgebra members membersDefined left cutoff center) =
      CanonicalIndexTables.admitted bound (table order localAlgebra members membersDefined right cutoff other))
    (termIn : term ∈ cutoff) (setIn : setTerm ∈ cutoff)
    (inside : InternalEvaluation.eval localAlgebra left term center ∈ memberSet localAlgebra members left setTerm center)
    (admittedIndex : CanonicalEnumeration.index order (memberSet localAlgebra members left setTerm center)
      (InternalEvaluation.eval localAlgebra left term center) ∈ bound) :
    InternalEvaluation.eval localAlgebra right term other ∈ memberSet localAlgebra members right setTerm other ∧
      CanonicalEnumeration.index order (memberSet localAlgebra members right setTerm other)
        (InternalEvaluation.eval localAlgebra right term other) =
      CanonicalEnumeration.index order (memberSet localAlgebra members left setTerm center)
        (InternalEvaluation.eval localAlgebra left term center) := by
  have result := CanonicalIndexTables.named_index_of_admitted_eq order (data localAlgebra members membersDefined)
    same termIn setIn
    (by simpa only [data,kpair.π₁_kpair,kpair.π₂_kpair] using inside)
    (by simpa only [data,kpair.π₁_kpair,kpair.π₂_kpair] using admittedIndex)
  simpa only [data,kpair.π₁_kpair,kpair.π₂_kpair] using result

theorem named_index_of_admitted_agreement (order : DefinableGlobalWellOrder V) (localAlgebra : LocalEvaluation.LocalAlgebra V)
    (members : V → V → V → V) (membersDefined : ℒₛₑₜ-function₃[V] members)
    {left right cutoff center other bound term setTerm : V}
    (same : ∀ entry, kpair.π₂ entry ∈ bound →
      (entry ∈ table order localAlgebra members membersDefined left cutoff center ↔
        entry ∈ table order localAlgebra members membersDefined right cutoff other))
    (termIn : term ∈ cutoff) (setIn : setTerm ∈ cutoff)
    (inside : InternalEvaluation.eval localAlgebra left term center ∈ memberSet localAlgebra members left setTerm center)
    (admittedIndex : CanonicalEnumeration.index order (memberSet localAlgebra members left setTerm center)
      (InternalEvaluation.eval localAlgebra left term center) ∈ bound) :
    InternalEvaluation.eval localAlgebra right term other ∈ memberSet localAlgebra members right setTerm other ∧
      CanonicalEnumeration.index order (memberSet localAlgebra members right setTerm other)
        (InternalEvaluation.eval localAlgebra right term other) =
      CanonicalEnumeration.index order (memberSet localAlgebra members left setTerm center)
        (InternalEvaluation.eval localAlgebra left term center) := by
  have result := CanonicalIndexTables.named_index_of_admitted_agreement order (data localAlgebra members membersDefined)
    same termIn setIn
    (by simpa only [data,kpair.π₁_kpair,kpair.π₂_kpair] using inside)
    (by simpa only [data,kpair.π₁_kpair,kpair.π₂_kpair] using admittedIndex)
  simpa only [data,kpair.π₁_kpair,kpair.π₂_kpair] using result

theorem index_bounded (order : DefinableGlobalWellOrder V) (localAlgebra : LocalEvaluation.LocalAlgebra V)
    (members : V → V → V → V) {placement position term setTerm upper : V}
    (injection : memberSet localAlgebra members placement setTerm position ≤# upper)
    (inside : InternalEvaluation.eval localAlgebra placement term position ∈ memberSet localAlgebra members placement setTerm position) :
    CanonicalEnumeration.index order (memberSet localAlgebra members placement setTerm position)
      (InternalEvaluation.eval localAlgebra placement term position) ∈ order.subsetPredecessorBound upper :=
  CanonicalEnumeration.index_bounded_of_injection order injection inside

end OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CanonicalIndices
