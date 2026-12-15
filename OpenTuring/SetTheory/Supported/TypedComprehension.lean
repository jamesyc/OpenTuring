module
public import OpenTuring.SetTheory.Supported.TypedSubsets
public import OpenTuring.SetTheory.Supported.SymmetricComprehension

/-! Fixed typed comprehension from the actual symmetric-comprehension
construction. Separation supplies the subset, and formula invariance proves
its stability from the supplied parameter support. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem TypedFormula.stage_comprehension {chainLength n : Nat}
    {sorts : Fin n → Fin chainLength} {candidate : Fin chainLength}
    (formula : TypedFormula (Fin.cases candidate sorts))
    {order : DefinableGlobalWellOrder V}
    {outer pool types books decoders actions height families support : V}
    (levels : Fin chainLength → V) (parameters : Fin n → V)
    (closed : ClosedPool order pool) (heightIn : height ∈ pool) (heightOrdinal : IsOrdinal height)
    (outerClosed : ClosedPool order outer) (poolInOuter : pool ∈ outer) (heightInOuter : height ∈ outer)
    (earlier : ∀ beta ∈ height, beta ≠ 0 → value types beta ∈ outer)
    (codes : ∀ beta ∈ height, beta ≠ 0 → value books beta ⊆ pool)
    (decoding : ∀ beta ∈ height, Decoding pool books beta (typeAt pool types beta) (value decoders beta))
    (equivariance : ∀ beta ∈ height, beta ≠ 0 → ∀ graph ∈ automorphisms pool books beta,
      DecodingCommutes pool books beta (value decoders beta) graph (value (value actions beta) graph))
    (raw : ∀ beta ∈ height, beta ≠ 0 → ∀ graph ∈ automorphisms pool books beta,
      value (value (value actions beta) graph) 0 = atomDerivative pool beta graph)
    (permutations : ∀ graph ∈ automorphisms pool books height, ∀ beta ∈ height,
      Permutation (typeAt pool types beta) (value (value families graph) beta))
    (compatible : ∀ graph ∈ automorphisms pool books height,
      AlternatesCompatible pool types books decoders height (value families graph))
    (below : levels candidate ∈ height)
    (formulaMaps : V → Fin chainLength → V)
    (formulaPermutations : ∀ graph ∈ automorphisms pool books height, ∀ sort,
      Permutation (typeAt pool types (levels sort)) (formulaMaps graph sort))
    (candidateMap : ∀ graph ∈ automorphisms pool books height,
      formulaMaps graph candidate = value (value families graph) (levels candidate))
    (membership : ∀ graph ∈ automorphisms pool books height,
      PreservesTypedMembership pool books decoders levels (formulaMaps graph))
    (finite : InternallyFinite support) (supportType : support ⊆ tokens pool height)
    (parameterSupport : ∀ graph ∈ automorphisms pool books height, Fixes graph support →
      ∀ i, (⟨parameters i,parameters i⟩ₖ : V) ∈ formulaMaps graph (sorts i)) :
    ∃ object ∈ stageObjects outer pool types books decoders height families,
      (∀ x, x ∈ objectExtension pool books decoders object (levels candidate) ↔
        x ∈ typeAt pool types (levels candidate) ∧
          formula.Holds pool types books decoders levels (x :> parameters)) ∧
      ObjectSupport pool books height families object support := by
  obtain ⟨object, objectIn, extension, supported⟩ := Supported.stage_comprehension
    closed heightIn heightOrdinal outerClosed poolInOuter heightInOuter earlier codes decoding equivariance raw
    permutations compatible below (formula.definedSubset_typed pool types books decoders levels parameters)
    finite supportType (fun graph graphIn fixed => by
      rw [← candidateMap graph graphIn]
      exact formula.definedSubset_image (formulaPermutations graph graphIn)
        (membership graph graphIn) parameters (parameterSupport graph graphIn fixed))
  refine ⟨object, objectIn, ?_, supported⟩
  intro x
  rw [extension]
  exact formula.mem_definedSubset pool types books decoders levels parameters x

end OpenTuring.SetTheory.Supported
