module
public import OpenTuring.SetTheory.Supported.PatternInjectivity
public import OpenTuring.SetTheory.Graphs.CardinalOperations

/-! A host set of objects with a common finite support has a represented
injection into the next closed pool. One automorphism moves the common
support; the small-pattern map is then injective on the entire set. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem common_support_cardLE {order : DefinableGlobalWellOrder V}
    {next small pool types books decoders height families objects source support : V}
    (closed : ClosedPool order pool) (heightIn : height ∈ pool) (ordinal : IsOrdinal height)
    (smallClosed : ClosedPool order small) (smallIndex : height ∈ small) (included : small ⊆ pool)
    (nextClosed : ClosedPool order next) (smallIn : small ∈ next)
    (levelBound : ∀ object ∈ objects, kpair.π₁ object ∈ next)
    (codes : LowerCodesIn small books height)
    (decoding : ∀ beta ∈ height, Decoding pool books beta (typeAt pool types beta) (value decoders beta))
    (permutations : ∀ graph ∈ automorphisms pool books height, ∀ beta ∈ height,
      Permutation (typeAt pool types beta) (value (value families graph) beta))
    (commutes : ∀ graph ∈ automorphisms pool books height, ∀ beta ∈ height,
      DecodingMaps pool books beta (value decoders beta) (derivative pool beta height graph)
        (value (value families graph) beta))
    (action : GroupAction (tokens pool height) (automorphisms pool books height)
      (fun object => object ∈ objects) (preobjectAct families))
    (formed : ∀ object ∈ objects, Preobject pool types height object)
    (typed : source ⊆ objects) (finite : InternallyFinite support)
    (supportType : support ⊆ tokens pool height)
    (supported : ∀ object ∈ source, ObjectSupport pool books height families object support) :
    source ≤# next := by
  have emptyClosed : ClosedTokens pool books height (∅ : V) :=
    ⟨fun _ member => (not_mem_empty member).elim, fun _ member => (not_mem_empty member).elim⟩
  obtain ⟨graph, graphIn, _, smallSupport⟩ := small_pool_conjugation closed heightIn smallClosed smallIndex included codes
    emptyClosed InternallyFinite.empty (empty_subset _) finite supportType
  have auto := (mem_automorphisms ..).mp graphIn
  have group := automorphism_family closed heightIn books
  have imageFinite := auto.image_finite finite (fun token member => (mem_tokens ..).mp (supportType token member))
  let code : V → V := fun object => pattern small pool books decoders (preobjectAct families graph object)
  have codeDefined : ℒₛₑₜ-function₁[V] code := by
    let _ := pattern_defined small pool books decoders
    let _ := preobjectAct_defined families
    unfold code
    definability
  apply cardLE_of_definable code codeDefined
  · intro object objectIn
    exact pattern_in_pool nextClosed smallIn (levelBound _ (action.preserves graph graphIn object (typed object objectIn)))
  · intro first firstIn second secondIn same
    have firstMoved := action.preserves graph graphIn first (typed first firstIn)
    have secondMoved := action.preserves graph graphIn second (typed second secondIn)
    have firstSupport := action.transport_support group (typed first firstIn) (supported first firstIn) supportType graphIn
    have secondSupport := action.transport_support group (typed second secondIn) (supported second secondIn) supportType graphIn
    have equal := pattern_injective_on_support closed heightIn ordinal smallClosed smallIndex included codes decoding
      permutations commutes imageFinite smallSupport (formed _ firstMoved) (formed _ secondMoved)
      firstSupport secondSupport same
    have reflected := congrArg (preobjectAct families (reverseGraph graph)) equal
    simpa only [action.reverse_apply group graphIn (typed first firstIn),
      action.reverse_apply group graphIn (typed second secondIn)] using reflected

end OpenTuring.SetTheory.Supported
