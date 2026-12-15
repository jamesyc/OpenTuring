module
public import OpenTuring.SetTheory.Supported.NamedSurjectivity

/-! Total surjective decoding closes the proper-stage bound in the outer
pool by its represented range clause. Only earlier-stage bounds are used. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem Preobject.level_in_pool {order : DefinableGlobalWellOrder V}
    {next pool types height object : V} (closed : ClosedPool order next) (heightIn : height ∈ next)
    (formed : Preobject pool types height object) : kpair.π₁ object ∈ next := by
  by_cases empty : kpair.π₂ object = ∅
  · rw [formed.2.1 empty]
    exact closed.natural zero_mem_ω
  · exact closed.transitive.transitive _ heightIn _ (formed.2.2 empty).1

theorem namedDecoder_carrier_bound {order : DefinableGlobalWellOrder V}
    {outer next small pool books decoders height families objects : V}
    (closed : ClosedPool order outer) (nextIn : next ∈ outer) (poolIn : pool ∈ outer)
    (bounded : objects ⊆ outer)
    (function : namedDecoder next small pool books decoders height families objects ∈
      objects ^ nameDomain pool height (names next small pool books decoders height families objects))
    (onto : range (namedDecoder next small pool books decoders height families objects) = objects) : objects ∈ outer := by
  have namesIn := closed.subsets next nextIn
    (names next small pool books decoders height families objects) (fun _ member => (mem_names.mp member).1)
  have domainIn := closed.subsets _ (closed.prod namesIn poolIn)
    (nameDomain pool height (names next small pool books decoders height families objects))
    (fun _ member => (mem_nameDomain.mp member).1)
  exact onto ▸ closed.range domainIn (mem_function_of_mem_function_of_subset function bounded)

theorem stage_namedDecoder {order : DefinableGlobalWellOrder V}
    {outer next small pool types books decoders height families : V}
    (closed : ClosedPool order pool) (heightIn : height ∈ pool) (ordinal : IsOrdinal height)
    (smallClosed : ClosedPool order small) (smallIndex : height ∈ small) (included : small ⊆ pool)
    (nextClosed : ClosedPool order next) (smallInNext : small ∈ next)
    (outerClosed : ClosedPool order outer) (poolInOuter : pool ∈ outer) (heightInOuter : height ∈ outer)
    (earlier : ∀ beta ∈ height, beta ≠ 0 → value types beta ∈ outer)
    (codes : LowerCodesIn small books height)
    (decoding : ∀ beta ∈ height, Decoding pool books beta (typeAt pool types beta) (value decoders beta))
    (laws : LowerActionLaws pool types books height families)
    (commutes : ∀ graph ∈ automorphisms pool books height, ∀ beta ∈ height,
      DecodingMaps pool books beta (value decoders beta) (derivative pool beta height graph)
        (value (value families graph) beta))
    (compatible : ∀ graph ∈ automorphisms pool books height,
      AlternatesCompatible pool types books decoders height (value families graph)) :
    let objects := stageObjects outer pool types books decoders height families
    let graph := namedDecoder next small pool books decoders height families objects
    graph ∈ objects ^ nameDomain pool height (names next small pool books decoders height families objects) ∧
      range graph = objects := by
  let objects := stageObjects outer pool types books decoders height families
  have action := stage_groupAction closed heightIn outerClosed poolInOuter heightInOuter earlier laws compatible
  have supported : ∀ object ∈ objects, SupportedObject pool types books decoders height families object :=
    fun _ member => (mem_stageObjects.mp member).2
  have formed : ∀ object ∈ objects, Preobject pool types height object := fun _ member => (supported _ member).1.1
  have defaultIn : (emptyPreobject : V) ∈ objects :=
    (SupportedObject.empty pool types books decoders height families).in_stage outerClosed poolInOuter heightInOuter earlier
  have unique := fun first second code => Name.unique closed heightIn ordinal smallClosed smallIndex included codes
    decoding laws.permutations commutes formed (first := first) (second := second) (code := code)
  have bound : ∀ object ∈ objects, kpair.π₁ object ∈ next := fun _ member =>
    (formed _ member).level_in_pool nextClosed (nextClosed.transitive.transitive _ smallInNext _ smallIndex)
  exact ⟨namedDecoder_function closed heightIn action defaultIn unique,
    namedDecoder_onto closed heightIn smallClosed smallIndex included nextClosed smallInNext bound codes action supported⟩

theorem stage_objects_in_outer {order : DefinableGlobalWellOrder V}
    {outer next small pool types books decoders height families : V}
    (closed : ClosedPool order pool) (heightIn : height ∈ pool) (ordinal : IsOrdinal height)
    (smallClosed : ClosedPool order small) (smallIndex : height ∈ small) (included : small ⊆ pool)
    (nextClosed : ClosedPool order next) (smallInNext : small ∈ next)
    (outerClosed : ClosedPool order outer) (nextInOuter : next ∈ outer) (poolInOuter : pool ∈ outer)
    (heightInOuter : height ∈ outer)
    (earlier : ∀ beta ∈ height, beta ≠ 0 → value types beta ∈ outer)
    (codes : LowerCodesIn small books height)
    (decoding : ∀ beta ∈ height, Decoding pool books beta (typeAt pool types beta) (value decoders beta))
    (laws : LowerActionLaws pool types books height families)
    (commutes : ∀ graph ∈ automorphisms pool books height, ∀ beta ∈ height,
      DecodingMaps pool books beta (value decoders beta) (derivative pool beta height graph)
        (value (value families graph) beta))
    (compatible : ∀ graph ∈ automorphisms pool books height,
      AlternatesCompatible pool types books decoders height (value families graph)) :
    stageObjects outer pool types books decoders height families ∈ outer := by
  obtain ⟨function, onto⟩ := stage_namedDecoder closed heightIn ordinal smallClosed smallIndex included
    nextClosed smallInNext outerClosed poolInOuter heightInOuter earlier codes decoding laws commutes compatible
  exact namedDecoder_carrier_bound outerClosed nextInOuter poolInOuter
    (fun _ member => (mem_stageObjects.mp member).1) function onto

end OpenTuring.SetTheory.Supported
