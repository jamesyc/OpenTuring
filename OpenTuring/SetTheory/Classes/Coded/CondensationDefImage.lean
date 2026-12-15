module
public import OpenTuring.SetTheory.Classes.Coded.CondensationHull
public import OpenTuring.SetTheory.Classes.FoundationIsomorphism
public import OpenTuring.SetTheory.Collapse.MembershipImages

/-! The definable-subset successor operation commutes with the collapse
of the constructed hierarchy/satisfaction hull. -/
@[expose] public section

namespace OpenTuring.SetTheory.Classes.CondensationHull

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.SetTheory.RelativeHierarchy
open OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Collapse
open OpenTuring.OmegaInterpretation

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {hull target graph : V} (closed : CondensationHull hull)
variable (collapse : MostowskiCollapse hull (fun a b : V => a ∈ b) target graph)

include closed collapse

theorem collapse_trace_satisfaction {d word index args images : V} (dIn : d ∈ hull)
    (formed : IsFormulaWord word) (indexIn : index ∈ lh word)
    (params : Tuple (hull ∩ d) args (nodeArity word index))
    (reads : ReadsTuple (graph ↾ (hull ∩ d)) args images) :
    Satisfies d word index args ↔ Satisfies (value graph d) word index images := by
  obtain ⟨function, onto⟩ := collapse.member_restriction dIn
  have preserves := satisfaction_of_graph_isomorphism function onto (fun a b x y left right =>
    collapse.reflects a b x y (restrict_subset graph (hull ∩ d) _ left)
      (restrict_subset graph (hull ∩ d) _ right))
  exact ((closed.trace_elementary dIn).2 word formed index indexIn args params).symm.trans
    (preserves word formed index indexIn args params images reads)

private theorem subset_image_description {d subset word index args images : V}
    (dIn : d ∈ hull) (subsetIn : subset ∈ hull)
    (formed : IsFormulaWord word) (indexIn : index ∈ lh word)
    (argsIn : args ∈ tupleUniverse (hull ∩ d))
    (arity : nodeArity word index = SetTheory.succ (lh args))
    (description : SatisfactionSubset d word index args subset)
    (reads : ReadsTuple (graph ↾ (hull ∩ d)) args images)
    {z : V} (zIn : z ∈ value graph d) :
    z ∈ value graph subset ↔ Satisfies (value graph d) word index (images ⁀' z) := by
  obtain ⟨function, onto⟩ := collapse.member_restriction dIn
  obtain ⟨a, edge⟩ := mem_range_iff.mp (onto.symm ▸ zIn)
  have aTrace := (mem_of_mem_functions function edge).1
  have aHull := (mem_inter_iff.mp aTrace).1
  have aD := (mem_inter_iff.mp aTrace).2
  have original := restrict_subset graph (hull ∩ d) _ edge
  have members := (collapse.reflects a subset z (value graph subset) original
    (collapse.value_entry subsetIn)).2.symm
  obtain ⟨sequence, _, entries⟩ := (mem_tupleUniverse _ _).mp argsIn
  have tuple : Tuple (hull ∩ d) args (lh args) := ⟨sequence, rfl, entries⟩
  have mapping := TupleSplit.reads_append reads sequence edge
  have truth := closed.collapse_trace_satisfaction collapse dIn formed indexIn
    (arity.symm ▸ tuple.append aTrace) mapping
  have described : a ∈ subset ↔ Satisfies d word index (args ⁀' a) := by
    rw [description a]
    exact and_iff_right aD
  exact members.trans (described.trans truth)

/-- This is the successor step of condensation. Both inclusions use
actual internally coded descriptions and finite tuple transport graphs. -/
theorem definableSubsets_image {d : V} (dIn : d ∈ hull) (nextIn : definableSubsets d ∈ hull) :
    value graph (definableSubsets d) = definableSubsets (value graph d) := by
  obtain ⟨function, onto⟩ := collapse.member_restriction dIn
  apply mem_ext_iff.mpr
  intro z
  constructor
  · intro present
    obtain ⟨subset, subsetIn, defined, rfl⟩ := (collapse.value_members nextIn z).mp present
    obtain ⟨descriptor, descriptorIn, details⟩ := closed.descriptor dIn subsetIn defined
    let word := kpair.π₁ descriptor
    let index := kpair.π₁ (kpair.π₂ descriptor)
    let args := kpair.π₂ (kpair.π₂ descriptor)
    obtain ⟨_, formed, indexIn, argsIn, arity, describes⟩ := details
    have argsHull : args ∈ hull := closed.second (closed.second descriptorIn)
    have argsTrace := closed.tuple_trace argsHull argsIn
    let images := tupleMap (graph ↾ (hull ∩ d)) args
    obtain ⟨imagesIn, sequence, length, entries⟩ := tupleMap_spec function argsTrace
    have reads : ReadsTuple (graph ↾ (hull ∩ d)) args images := ⟨sequence, length, entries⟩
    apply (mem_definableSubsets _ _).mpr
    refine ⟨collapse.value_subset subsetIn dIn ((mem_definableSubsets _ _).mp defined).1,
      word, formed, index, indexIn, images, imagesIn, ?_, ?_⟩
    · exact arity.trans (congrArg SetTheory.succ length.symm)
    · intro a aIn
      exact subset_image_description closed collapse dIn subsetIn formed indexIn argsTrace arity describes reads aIn
  · intro defined
    obtain ⟨word, wordIn, formed, index, indexIn, images, imagesIn, arity, describes⟩ :=
      descriptors_of_record_tuples (subset_refl (formulaRecordTuples V)) defined
    obtain ⟨args, argsIn, sequence, length, entries⟩ := tuple_preimage_spec function onto imagesIn
    have reads : ReadsTuple (graph ↾ (hull ∩ d)) args images := ⟨sequence, length, entries⟩
    have indexNat : index ∈ (ω : V) := IsTransitive.ω.transitive _ formed.2.1 _ indexIn
    have argsHull : args ∈ hull := closed.tuples args (Recursion.tupleUniverse_mono
      (fun _ hx => (mem_inter_iff.mp hx).1) args argsIn)
    obtain ⟨subset, subsetIn, description⟩ := closed.definable_subset dIn (closed.words word wordIn)
      (closed.naturals index indexNat) argsHull
    have argsD := Recursion.tupleUniverse_mono (fun _ hx => (mem_inter_iff.mp hx).2) args argsIn
    have inputArity : nodeArity word index = SetTheory.succ (lh args) :=
      arity.trans (congrArg SetTheory.succ length)
    have subsetD : subset ⊆ d := fun x hx => ((description x).mp hx).1
    have subsetDefined : subset ∈ definableSubsets d := by
      apply (mem_definableSubsets _ _).mpr
      refine ⟨subsetD, word, formed, index, indexIn, args, argsD, inputArity, ?_⟩
      intro a aIn
      rw [description a]
      exact and_iff_right aIn
    have small := collapse.value_subset subsetIn dIn subsetD
    have zSmall := ((mem_definableSubsets _ _).mp defined).1
    have agrees (a : V) (aIn : a ∈ value graph d) : a ∈ value graph subset ↔ a ∈ z :=
      (subset_image_description closed collapse dIn subsetIn formed indexIn argsIn inputArity
        description reads aIn).trans (describes a aIn).symm
    have same : value graph subset = z := by
      apply mem_ext_iff.mpr
      intro a
      constructor
      · intro member
        exact (agrees a (small a member)).mp member
      · intro member
        exact (agrees a (zSmall a member)).mpr member
    exact (collapse.value_members nextIn z).mpr ⟨subset, subsetIn, subsetDefined, same.symm⟩

end OpenTuring.SetTheory.Classes.CondensationHull
