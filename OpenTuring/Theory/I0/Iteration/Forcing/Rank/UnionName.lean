module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingLevyClosure
public import OpenTuring.SetTheory.Forcing.Rank.ValueMapsGeneric

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing
open OpenTuring.Theory.I0.Iteration
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.OrdinalChoice
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem NameModel.mem_union_names {M : Type} [SetStructure M] {Q o : V} (N : NameModel Q o M) {s D B : V}
    (fn : s ∈ B ^ D) (z : M) : z ∈ N.val (⋃ˢ range s) ↔ ∃ i ∈ D, z ∈ N.val (value s i) := by
  letI := IsFunction.of_mem fn
  constructor
  · intro hz
    obtain ⟨u,p,entry,hp,rfl⟩ := (N.members z _).mp hz
    obtain ⟨b,hb,atB⟩ := mem_sUnion_iff.mp entry
    obtain ⟨i,edge⟩ := mem_range_iff.mp hb
    exact ⟨i,(mem_of_mem_functions fn edge).1,value_of_entry edge ▸ (N.members _ b).mpr ⟨u,p,atB,hp,rfl⟩⟩
  · rintro ⟨i,hi,hz⟩
    obtain ⟨u,p,entry,hp,rfl⟩ := (N.members _ _).mp hz
    exact (N.members _ _).mpr ⟨u,p,mem_sUnion_iff.mpr
      ⟨_,mem_range_of_kpair_mem (function_value_entry fn hi),entry⟩,hp,rfl⟩

variable {Q o one : V}
variable (trans : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, Refines o a b → Refines o b c → Refines o a c)
variable (refl : ∀ p ∈ Q, Refines o p p) (H : GroundGeneric Q (Refines o)) (inQ : one ∈ Q) (top : ∀ p ∈ Q, Refines o p one)

/-- Pointwise evaluation of a ground sequence is a sequence in the
extension, even when its length is nonstandard. Union of its ground
names evaluates to the union of the range of that internal sequence. -/
theorem evaluate_sequence {s D B : V} (fn : s ∈ B ^ D) (C : GenericExtension trans H refl)
    (typed : ∀ i ∈ D, (genericNameModel trans H refl).val (value s i) ∈ C) :
    letI := generic_extension_zf trans H refl inQ top
    let N := genericNameModel trans H refl
    let f := check trans H refl one
    ∃ g ∈ C ^ (f D), (∀ i ∈ D, value g (f i) = N.val (value s i)) ∧ N.val (⋃ˢ range s) = ⋃ˢ range g := by
  letI := generic_extension_zf trans H refl inQ top
  let N := genericNameModel trans H refl
  let j := checkEmbedding trans H refl inQ top
  let f := j.toEmbedding
  obtain ⟨e,ef,_,edges⟩ := evaluation_graph_values trans H refl inQ top B
  let g := compose (f s) e
  have gf := compose_function (j.map_function fn) ef
  letI := IsFunction.of_mem gf
  have read (i : V) (hi : i ∈ D) : value g (f i) = N.val (value s i) := by
    have edge := function_value_entry fn hi
    exact value_of_entry (f := g) (kpair_mem_compose_iff.mpr ⟨_,(j.edge_iff _ _ _).mpr edge,edges _ (mem_of_mem_functions fn edge).2⟩)
  have origin {z : GenericExtension trans H refl} (hz : z ∈ range g) : ∃ i ∈ D, z = N.val (value s i) := by
    obtain ⟨k,hit⟩ := mem_range_iff.mp hz
    obtain ⟨i,hi,rfl⟩ := (j.mem_image_iff k D).mp (mem_of_mem_functions gf hit).1
    exact ⟨i,hi,(value_of_entry hit).symm.trans (read i hi)⟩
  have into : range g ⊆ C := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := origin hz
    exact typed i hi
  refine ⟨g,mem_function_of_mem_function_of_subset (mem_function_range_of_mem_function gf) into,read,mem_ext_iff.mpr fun z => ?_⟩
  rw [N.mem_union_names fn,mem_sUnion_iff]
  constructor
  · rintro ⟨i,hi,member⟩
    have k := (j.mem_iff i D).mpr hi
    exact ⟨_,mem_range_of_kpair_mem (function_value_entry gf k),(read i hi).symm ▸ member⟩
  · rintro ⟨a,ha,member⟩
    obtain ⟨i,hi,rfl⟩ := origin ha
    exact ⟨i,hi,member⟩

/-- Unions give lower bounds in a successor iterand without a choice
function selecting a new representative name. -/
theorem levy_union_name {s B : V} (α : Ordinal V) (fn : s ∈ B ^ α.val)
    (γ : Ordinal (GenericExtension trans H refl)) (X : GenericExtension trans H refl)
    (localLaws : letI := generic_extension_zf trans H refl inQ top
      let j := checkEmbedding trans H refl inQ top
      let N := genericNameModel trans H refl
      let a := (j.map_ordinal α.val α.ordinal).toOrdinal
      RegularLength γ.val ∧ (0 : GenericExtension trans H refl) ∈ γ.val ∧ a < γ ∧ HistoryChoice a.val ∧
        (∀ i ∈ α.val, N.val (value s i) ∈ levy γ.val X) ∧
        ∀ i ∈ α.val, ∀ k ∈ i, N.val (value s k) ⊆ N.val (value s i)) :
    letI := generic_extension_zf trans H refl inQ top
    (genericNameModel trans H refl).val (⋃ˢ range s) ∈ levy γ.val X := by
  letI := generic_extension_zf trans H refl inQ top
  let j := checkEmbedding trans H refl inQ top
  let N := genericNameModel trans H refl
  let a := (j.map_ordinal α.val α.ordinal).toOrdinal
  obtain ⟨reg,positive,before,dc,typed,inc⟩ := localLaws
  obtain ⟨g,gf,reads,eq⟩ := evaluate_sequence trans refl H inQ top fn (levy γ.val X) typed
  apply eq.symm ▸ levy_union_mem γ a reg positive before dc gf
  intro u hu v hv
  obtain ⟨i,hi,rfl⟩ := (j.mem_image_iff u α.val).mp hu
  obtain ⟨k,hk,rfl⟩ := (j.mem_image_iff v i).mp hv
  change value g (check trans H refl one k) ⊆ value g (check trans H refl one i)
  rw [reads i hi,reads k (α.ordinal.toIsTransitive.transitive i hi k hk)]
  exact inc i hi k hk

end OpenTuring.SetTheory.Forcing
