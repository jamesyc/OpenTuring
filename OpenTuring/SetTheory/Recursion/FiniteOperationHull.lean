module
public import OpenTuring.SetTheory.Recursion.FinitaryHull
public import OpenTuring.SetTheory.Omega.NaturalBounds

/-! A finite catalogue of definable operations can be closed simultaneously
using the same internal finite tuple hull construction. -/
@[expose] public section

namespace OpenTuring.SetTheory.Recursion

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Coding.FormulaWords
open OpenTuring.SetTheory.Order OpenTuring.OmegaInterpretation

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def FiniteOperationQuery {n : Nat} (operations : Fin n → V → V) (query output : V) : Prop :=
  ∃ i : Fin n, kpair.π₁ query = (i.val : V) ∧ output = operations i (kpair.π₂ query)

theorem finiteOperationQuery_defined {n : Nat} (operations : Fin n → V → V)
    (defined : ∀ i, ℒₛₑₜ-function₁[V] (operations i)) :
    ℒₛₑₜ-relation[V] (FiniteOperationQuery operations) := by
  unfold FiniteOperationQuery
  apply Language.Definable.fintype_exs
  intro i
  have operation := defined i
  definability

theorem finite_operation_hull_exists (order : DefinableGlobalWellOrder V) {n : Nat}
    (operations : Fin n → V → V) (defined : ∀ i, ℒₛₑₜ-function₁[V] (operations i))
    {seed k : V} (ordinal : IsOrdinal k) (infinite : (ω : V) ⊆ k) (seedBound : seed ≤# k) :
    ∃ hull, seed ⊆ hull ∧ hull ≤# k ∧
      ∀ i : Fin n, ∀ args ∈ tupleUniverse hull, operations i args ∈ hull := by
  let query := FiniteOperationQuery operations
  have queryDef := finiteOperationQuery_defined operations defined
  let operation := order.select query queryDef
  have operationDef := order.select_defined queryDef
  have applies (i : Fin n) (args : V) : operation (⟨(i.val : V), args⟩ₖ : V) = operations i args := by
    have inhabited : ∃ y, query (⟨(i.val : V), args⟩ₖ : V) y := by
      refine ⟨operations i args, i, ?_, ?_⟩ <;> simp
    obtain ⟨j, same, selected⟩ := order.select_spec queryDef _ inhabited
    have equal : (i.val : V) = (j.val : V) := by
      simpa only [kpair.π₁_kpair] using same
    have indices : i = j := Fin.ext (ofNat_injective (V := V) equal)
    simpa only [indices, kpair.π₂_kpair] using selected
  have labelBound : (n : V) ≤# k := cardLE_of_subset
    (subset_trans (IsTransitive.ω.transitive _ (ofNat_mem_ω n)) infinite)
  obtain ⟨hull, contains, small, closed, _⟩ :=
    least_finitary_hull_exists order ordinal infinite operation operationDef labelBound seedBound
  refine ⟨hull, contains, small, ?_⟩
  intro i args argsIn
  exact applies i args ▸ closed (i.val : V) (ofNat_mem_of_lt i.isLt) args argsIn

end OpenTuring.SetTheory.Recursion
