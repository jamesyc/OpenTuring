module
public import OpenTuring.SetTheory.Supported.Patterns
public import OpenTuring.SetTheory.Supported.PreobjectActions

/-! A common finite support in the small pool makes the represented
pattern injective. The proof moves one lower descriptor at a time using
the actual top automorphism and its derivative. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem pattern_contents_subset {order : DefinableGlobalWellOrder V}
    {small pool types books decoders height families base first second : V}
    (closed : ClosedPool order pool) (heightIn : height ∈ pool) (ordinal : IsOrdinal height)
    (smallClosed : ClosedPool order small) (smallIndex : height ∈ small) (included : small ⊆ pool)
    (codes : LowerCodesIn small books height)
    (decoding : ∀ beta ∈ height, Decoding pool books beta (typeAt pool types beta) (value decoders beta))
    (permutations : ∀ graph ∈ automorphisms pool books height, ∀ beta ∈ height,
      Permutation (typeAt pool types beta) (value (value families graph) beta))
    (commutes : ∀ graph ∈ automorphisms pool books height, ∀ beta ∈ height,
      DecodingMaps pool books beta (value decoders beta) (derivative pool beta height graph)
        (value (value families graph) beta))
    (baseClosed : ClosedTokens pool books height base) (baseFinite : InternallyFinite base)
    (baseSmall : base ⊆ tokens small height)
    (firstFormed : Preobject pool types height first)
    (firstSupport : ObjectSupport pool books height families first base)
    (secondSupport : ObjectSupport pool books height families second base)
    (same : pattern small pool books decoders first = pattern small pool books decoders second) :
    kpair.π₂ first ⊆ kpair.π₂ second := by
  intro object objectIn
  have nonempty : kpair.π₂ first ≠ ∅ := fun empty => not_mem_empty (empty ▸ objectIn)
  obtain ⟨below, typed⟩ := firstFormed.2.2 nonempty
  obtain ⟨sameLevel, sameEntries⟩ := pattern_equal.mp same
  obtain ⟨code, tuple, descriptor, decodeEntry⟩ := (decoding _ below).exists_descriptor (typed object objectIn)
  obtain ⟨graph, graphIn, fixed, mapped, mappedSmall, targetDescriptor, tupleMaps⟩ :=
    small_pool_descriptor_conjugation closed heightIn ordinal smallClosed smallIndex included codes
      baseClosed baseFinite baseSmall below descriptor
  have permutation := permutations graph graphIn _ below
  obtain ⟨target, _, imageEntry⟩ := exists_of_mem_function permutation.function object (typed object objectIn)
  have targetEntry := commutes graph graphIn _ below code tuple mapped object target
    descriptor targetDescriptor tupleMaps decodeEntry imageEntry
  have firstInvariant := congrArg kpair.π₂ (firstSupport graph graphIn fixed)
  simp only [movePreobject_contents] at firstInvariant
  have targetFirst : target ∈ kpair.π₂ first := firstInvariant ▸
    mem_relationImage.mpr ⟨object, objectIn, imageEntry⟩
  have pairSmall := smallClosed.orderedPair (descriptor.code_in_small smallClosed codes below) mappedSmall
  have firstPattern := patternEntries_pair.mpr ⟨pairSmall, targetDescriptor, target, targetFirst, targetEntry⟩
  have secondPattern := patternEntries_pair.mp (sameEntries ▸ firstPattern)
  rw [← sameLevel] at secondPattern
  obtain ⟨other, otherIn, otherEntry⟩ := secondPattern.2.2
  have targetEq := (decoding _ below).unique targetEntry otherEntry
  have targetSecond : target ∈ kpair.π₂ second := targetEq.symm ▸ otherIn
  have secondInvariant := congrArg kpair.π₂ (secondSupport graph graphIn fixed)
  simp only [movePreobject_contents] at secondInvariant
  rw [← sameLevel] at secondInvariant
  obtain ⟨original, originalIn, originalEdge⟩ := mem_relationImage.mp (secondInvariant.symm ▸ targetSecond)
  exact (permutation.injective object original target imageEntry originalEdge).symm ▸ originalIn

theorem pattern_injective_on_support {order : DefinableGlobalWellOrder V}
    {small pool types books decoders height families support first second : V}
    (closed : ClosedPool order pool) (heightIn : height ∈ pool) (ordinal : IsOrdinal height)
    (smallClosed : ClosedPool order small) (smallIndex : height ∈ small) (included : small ⊆ pool)
    (codes : LowerCodesIn small books height)
    (decoding : ∀ beta ∈ height, Decoding pool books beta (typeAt pool types beta) (value decoders beta))
    (permutations : ∀ graph ∈ automorphisms pool books height, ∀ beta ∈ height,
      Permutation (typeAt pool types beta) (value (value families graph) beta))
    (commutes : ∀ graph ∈ automorphisms pool books height, ∀ beta ∈ height,
      DecodingMaps pool books beta (value decoders beta) (derivative pool beta height graph)
        (value (value families graph) beta))
    (finite : InternallyFinite support) (smallSupport : support ⊆ tokens small height)
    (firstFormed : Preobject pool types height first) (secondFormed : Preobject pool types height second)
    (firstSupport : ObjectSupport pool books height families first support)
    (secondSupport : ObjectSupport pool books height families second support)
    (same : pattern small pool books decoders first = pattern small pool books decoders second) : first = second := by
  have typed : support ⊆ tokens pool height := subset_trans smallSupport (tokens_mono included)
  obtain ⟨base, baseFinite, closure, _⟩ := tokenClosure_exists closed heightIn books finite typed
  have baseSmall := tokenClosure_restrict closed heightIn smallClosed smallIndex included books
    finite smallSupport closure
  have firstBase : ObjectSupport pool books height families first base :=
    fun graph graphIn fixed => firstSupport graph graphIn (fun point inside => fixed point (closure.2.1 point inside))
  have secondBase : ObjectSupport pool books height families second base :=
    fun graph graphIn fixed => secondSupport graph graphIn (fun point inside => fixed point (closure.2.1 point inside))
  have forward := pattern_contents_subset closed heightIn ordinal smallClosed smallIndex included codes decoding
    permutations commutes closure.1 baseFinite baseSmall firstFormed firstBase secondBase same
  have backward := pattern_contents_subset closed heightIn ordinal smallClosed smallIndex included codes decoding
    permutations commutes closure.1 baseFinite baseSmall secondFormed secondBase firstBase same.symm
  have sameContents := SetTheory.subset_antisymm forward backward
  calc
    first = (⟨kpair.π₁ first, kpair.π₂ first⟩ₖ : V) := firstFormed.1
    _ = (⟨kpair.π₁ second, kpair.π₂ second⟩ₖ : V) := by rw [(pattern_equal.mp same).1, sameContents]
    _ = second := secondFormed.1.symm

end OpenTuring.SetTheory.Supported
