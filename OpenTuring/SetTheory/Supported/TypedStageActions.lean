module
public import OpenTuring.SetTheory.Supported.TypedSemantics
public import OpenTuring.SetTheory.Supported.StageInvariant

/-! Adjacent membership preservation is derived from the actual ordinary
stage invariant and its represented derivative actions. The fixed-formula
isomorphism theorem therefore has a concrete stage-level implementation. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem OrdinaryStage.adjacent_membership_image {order : DefinableGlobalWellOrder V}
    {pool types books decoders actions upper lower graph x y x' y' : V}
    (stage : OrdinaryStage pool types books decoders actions upper)
    (closed : ClosedPool order pool) (upperIn : upper ∈ pool) (ordinal : IsOrdinal upper)
    (raw : value decoders 0 = rawDecoder pool books)
    (decoding : ∀ beta ∈ upper, Decoding pool books beta (typeAt pool types beta) (value decoders beta))
    (earlier : ∀ beta ∈ upper, beta ≠ 0 → OrdinaryStage pool types books decoders actions beta)
    (lowerIn : lower ∈ upper) (lowerProper : lower ≠ 0)
    (graphIn : graph ∈ automorphisms pool books upper)
    (lowerEdge : (⟨x,x'⟩ₖ : V) ∈ value (value actions lower) (derivative pool lower upper graph))
    (upperEdge : (⟨y,y'⟩ₖ : V) ∈ value (value actions upper) graph) :
    x ∈ objectExtension pool books decoders y lower ↔
      x' ∈ objectExtension pool books decoders y' lower := by
  have earlierActions : ∀ beta ∈ upper, beta ≠ 0 →
      StageActionLaws pool books beta (typeAt pool types beta) (value actions beta) := by
    intro beta betaIn proper
    rw [typeAt_proper proper]
    exact (earlier beta betaIn proper).action
  have earlierMaps : ∀ beta ∈ upper, beta ≠ 0 → ∀ moving ∈ automorphisms pool books beta,
      DecodingMaps pool books beta (value decoders beta) moving (value (value actions beta) moving) :=
    fun beta betaIn proper => (earlier beta betaIn proper).decoder_maps
  have earlierLiterals : ∀ beta ∈ upper, beta ≠ 0 → ∀ moving ∈ automorphisms pool books beta,
      ∀ label ∈ Pool.labels pool,
      (⟨literal pool label, preobjectAct (lowerFamilies pool books actions beta) moving (literal pool label)⟩ₖ : V) ∈
        value (value actions beta) moving := by
    intro beta betaIn proper moving movingIn label labelIn
    exact (earlier beta betaIn proper).action_entries moving movingIn _
      ((earlier beta betaIn proper).literals label labelIn)
  have laws := lowerFamilies_laws closed upperIn ordinal earlierActions
  have compatible := lowerFamilies_alternates closed upperIn ordinal raw decoding
    earlierActions earlierMaps earlierLiterals graphIn
  have permutation := stage.action.permutations graph graphIn
  have yIn := (mem_of_mem_functions permutation.function upperEdge).1
  have canonical := stage.action_entries graph graphIn y yIn
  have same : y' = preobjectAct (lowerFamilies pool books actions upper) graph y := by
    let _ := IsFunction.of_mem permutation.function
    exact IsFunction.unique upperEdge canonical
  have edge : (⟨x,x'⟩ₖ : V) ∈ value (value (lowerFamilies pool books actions upper) graph) lower := by
    rw [lowerFamilies_lookup graphIn lowerIn, lowerAction_proper lowerProper]
    exact lowerEdge
  rw [same]
  exact (objectExtension_membership_image (laws.permutations graph graphIn) compatible
    (stage.supported y yIn).1.1 lowerIn edge).symm

/-- Token automorphisms on a finite proper-level chain, with the adjacent
derivative equations made explicit. The object maps are the actual stage
action graphs, not externally chosen permutations. -/
theorem preservesTypedMembership_of_stages {height : Nat} {order : DefinableGlobalWellOrder V}
    {pool types books decoders actions : V} {levels tokenMaps : Fin height → V}
    (closed : ClosedPool order pool)
    (indices : ∀ sort, levels sort ∈ pool ∧ IsOrdinal (levels sort) ∧ levels sort ≠ 0)
    (increases : ∀ lower upper, NextSort lower upper → levels lower ∈ levels upper)
    (raw : value decoders 0 = rawDecoder pool books)
    (decoding : ∀ sort, ∀ beta ∈ levels sort,
      Decoding pool books beta (typeAt pool types beta) (value decoders beta))
    (earlier : ∀ sort, ∀ beta ∈ levels sort, beta ≠ 0 →
      OrdinaryStage pool types books decoders actions beta)
    (stages : ∀ sort, OrdinaryStage pool types books decoders actions (levels sort))
    (automorphisms : ∀ sort, tokenMaps sort ∈ Supported.automorphisms pool books (levels sort))
    (derivatives : ∀ lower upper, NextSort lower upper →
      tokenMaps lower = derivative pool (levels lower) (levels upper) (tokenMaps upper)) :
    PreservesTypedMembership pool books decoders levels
      (fun sort => value (value actions (levels sort)) (tokenMaps sort)) := by
  intro lower upper adjacent x y x' y' lowerEdge upperEdge
  dsimp only at lowerEdge upperEdge
  rw [derivatives lower upper adjacent] at lowerEdge
  exact (stages upper).adjacent_membership_image closed (indices upper).1 (indices upper).2.1
    raw (decoding upper) (earlier upper) (increases lower upper adjacent) (indices lower).2.2
    (automorphisms upper) lowerEdge upperEdge

theorem typed_permutations_of_stages {height : Nat}
    {pool types books decoders actions : V} {levels tokenMaps : Fin height → V}
    (proper : ∀ sort, levels sort ≠ 0)
    (stages : ∀ sort, OrdinaryStage pool types books decoders actions (levels sort))
    (automorphisms : ∀ sort, tokenMaps sort ∈ Supported.automorphisms pool books (levels sort)) :
    ∀ sort, Permutation (typeAt pool types (levels sort))
      (value (value actions (levels sort)) (tokenMaps sort)) := by
  intro sort
  rw [typeAt_proper (proper sort)]
  exact (stages sort).action.permutations _ (automorphisms sort)

end OpenTuring.SetTheory.Supported
