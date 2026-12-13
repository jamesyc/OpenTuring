module
public import OpenTuring.Theory.I0.Iteration.InverseReflection.Lift

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Graphs (function_value_entry)
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.Theory.I0.Iteration.InverseReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.Theory.I0.Iteration OpenTuring.SetTheory.Graphs
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Glue the compatible bounded pieces of successive preimages into one
subset of the smaller rank. Both the table and its eventual values are
internal to the model. -/
theorem glue_preimage {D cuts past : V} (transitive : IsTransitive D)
    (inside : ∀ i ∈ (ω : V), znth cuts i ∈ D)
    (stable : ∀ i ∈ (ω : V), ∀ m ∈ (ω : V), i ⊆ m →
      znth past i ∩ znth cuts i = znth past m ∩ znth cuts i) :
    ∃ A ∈ ℘ D, ∀ i ∈ (ω : V), A ∩ znth cuts i = znth past i ∩ znth cuts i := by
  let P (x : V) := ∃ k ∈ (ω : V), ∀ m ∈ (ω : V), k ⊆ m → x ∈ znth past m
  have defP : ℒₛₑₜ-predicate[V] P := by unfold P; definability
  let A := sep D P defP
  have reads {x : V} : x ∈ A ↔ x ∈ D ∧ P x := mem_sep_iff
  refine ⟨A,mem_power_iff.mpr (fun x hx => (reads.mp hx).1),fun i hi => mem_ext_iff.mpr fun x => ?_⟩
  rw [mem_inter_iff,mem_inter_iff]
  constructor
  · rintro ⟨hx,cut⟩
    obtain ⟨_,k,hk,late⟩ := reads.mp hx
    obtain ⟨m,hm,im,km⟩ := common_time hi hk
    have mem : x ∈ znth past m ∩ znth cuts i := mem_inter_iff.mpr ⟨late m hm km,cut⟩
    exact mem_inter_iff.mp ((stable i hi m hm im).symm ▸ mem)
  · rintro ⟨hx,cut⟩
    have mem : x ∈ znth past i ∩ znth cuts i := mem_inter_iff.mpr ⟨hx,cut⟩
    exact ⟨reads.mpr ⟨transitive.transitive _ (inside i hi) _ cut,i,hi,fun m hm im =>
      (mem_inter_iff.mp (show x ∈ znth past m ∩ znth cuts i from stable i hi m hm im ▸ mem)).1⟩,cut⟩

/-- The target parameter is hit in the canonical power lift once its
backward sequence has compatible slices and the images of those slices
exhaust the target rank (Cramer, Lemma 2.9). -/
theorem lift_captures_target {D W J cuts past B : V} (transitive : IsTransitive D) (sub : D ⊆ W)
    (fn : J ∈ W ^ D) (bounded : B ⊆ W)
    (mono : ∀ x ∈ D, ∀ y ∈ D, x ⊆ y → value J x ⊆ value J y)
    (inside : ∀ i ∈ (ω : V), znth cuts i ∈ D) (small : ∀ x ∈ D, ∃ i ∈ (ω : V), x ⊆ znth cuts i)
    (slices : ∀ i ∈ (ω : V), znth past i ∩ znth cuts i ∈ D)
    (stable : ∀ i ∈ (ω : V), ∀ m ∈ (ω : V), i ⊆ m →
      znth past i ∩ znth cuts i = znth past m ∩ znth cuts i)
    (cover : ∀ y ∈ B, ∃ i ∈ (ω : V), y ∈ value J (znth cuts i))
    (mapSlice : ∀ i ∈ (ω : V), value J (znth past i ∩ znth cuts i) = B ∩ value J (znth cuts i)) :
    ∃ A ∈ ℘ D, carrierLift W J A = B := by
  obtain ⟨A,hA,agrees⟩ := glue_preimage transitive inside stable
  letI := IsFunction.of_mem fn
  refine ⟨A,hA,mem_ext_iff.mpr fun y => ?_⟩
  rw [lift_reads]
  constructor
  · rintro ⟨_,d,_,z,edge,yz⟩
    have dom := (mem_of_mem_functions fn edge).1
    obtain ⟨i,hi,low⟩ := small _ dom
    have contained : A ∩ d ⊆ znth past i ∩ znth cuts i := by
      rw [← agrees i hi]
      exact fun t ht => mem_inter_iff.mpr ⟨(mem_inter_iff.mp ht).1,low t ht⟩
    have lower := mono _ dom _ (slices i hi) contained
    have found := lower y ((value_of_entry edge).symm ▸ yz)
    rw [mapSlice i hi] at found
    exact (mem_inter_iff.mp found).1
  · intro yB
    obtain ⟨i,hi,reaches⟩ := cover y yB
    refine ⟨bounded _ yB,znth cuts i,sub _ (inside i hi),value J (znth past i ∩ znth cuts i),?_,?_⟩
    · rw [agrees i hi]
      exact function_value_entry fn (slices i hi)
    · rw [mapSlice i hi]
      exact mem_inter_iff.mpr ⟨yB,reaches⟩

end OpenTuring.Theory.I0.Iteration.InverseReflection
