module
public import OpenTuring.SetTheory.Graphs.BoundedRelation
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.RankCertificates
public import OpenTuring.SetTheory.Forcing.Rank.ValueMapsGeneric

@[expose] public section


open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevel_defined mem_cumulativeLevel)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing.RankForcing
open OpenTuring.Theory.I0.Iteration
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Coding.SetElementarity
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Valuation never raises rank. This is induction in the model,
including at its nonstandard ordinals. -/
theorem value_rank (F : V) (α : Ordinal V) (x : V) (hx : x ∈ cumulativeLevel α.val) :
    nameValue F x ∈ cumulativeLevel α.val := by
  let P (i : V) := ∀ a ∈ cumulativeLevel i, nameValue F a ∈ cumulativeLevel i
  have d : ℒₛₑₜ-predicate[V] P := by
    have := cumulativeLevel_defined (V := V)
    have := nameValue_definable F
    unfold P
    definability
  have all : ∀ i : Ordinal V, P i.val := by
    apply transfinite_induction P d
    intro i before a inside
    obtain ⟨b,hb,sub⟩ := (mem_cumulativeLevel i).mp inside
    let β := (i.ordinal.of_mem hb).toOrdinal
    apply (mem_cumulativeLevel i).mpr
    refine ⟨b,hb,fun u hu => ?_⟩
    obtain ⟨y,⟨p,_,edge⟩,rfl⟩ := (mem_nameValue F a u).mp hu
    exact before β hb y (pair_components_in (OpenTuring.SetTheory.Rank.level_transitive β) (sub _ edge)).1
  exact all α x hx

/-- Old members of a cumulative level remain in the corresponding
extension level. Equality of the two levels would require a separate
preservation argument for subsets. -/
theorem map_level_subset {M : Type} [SetStructure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (j : MembershipEndEmbedding V M) (α : Ordinal V) :
    j.toEmbedding (cumulativeLevel α.val) ⊆ cumulativeLevel (j.toEmbedding α.val) := by
  let f := j.toEmbedding
  let A := α.succ.val
  let names := cumulativeLevel (V := V)
  have defN : ℒₛₑₜ-function₁[V] names := cumulativeLevel_defined
  let g := functionGraphOver A names defN
  have entry (a : V) (ha : a ∈ A) : (⟨a,names a⟩ₖ : V) ∈ g := (functionGraphOver_apply A names defN a _).mpr ⟨ha,rfl⟩
  have fn : g ∈ range g ^ A := functionGraphOver_function A _ names defN fun a ha => mem_range_of_kpair_mem (entry a ha)
  let := IsFunction.of_mem (j.map_function fn)
  have read (a : V) (ha : a ∈ A) : value (f g) (f a) = f (names a) :=
    value_of_entry ((j.edge_iff g _ _).mpr (entry a ha))
  let P (i : M) := i ∈ f A → value (f g) i ⊆ cumulativeLevel i
  have d : ℒₛₑₜ-predicate[M] P := by
    have := cumulativeLevel_defined (V := M)
    unfold P
    definability
  have law : ∀ i : Ordinal M, P i.val := by
    apply transfinite_induction P d
    intro i prior hi
    obtain ⟨a,ha,same⟩ := (j.mem_image_iff i.val A).mp hi
    let k := (α.succ.ordinal.of_mem ha).toOrdinal
    intro z hz
    have inside : z ∈ f (names a) := read a ha ▸ same ▸ hz
    obtain ⟨x,hx,rfl⟩ := (j.mem_image_iff z _).mp inside
    obtain ⟨b,hb,sub⟩ := (mem_cumulativeLevel k).mp hx
    have lt : f b ∈ i.val := same.symm ▸ (j.mem_iff b a).mpr hb
    have bIn : b ∈ A := α.succ.ordinal.toIsTransitive.transitive a ha b hb
    have small := prior (i.ordinal.of_mem lt).toOrdinal lt ((j.mem_iff b A).mpr bIn)
    apply (mem_cumulativeLevel i).mpr
    refine ⟨f b,lt,fun y hy => ?_⟩
    have before : y ∈ f (names b) := j.map_subset sub y hy
    exact small y ((read b bIn).symm ▸ before)
  have member : α.val ∈ A := mem_succ_self _
  let endRank : Ordinal M := ⟨f α.val,j.map_ordinal α.val α.ordinal⟩
  have result : value (f g) (f α.val) ⊆ cumulativeLevel (f α.val) :=
    law endRank ((j.mem_iff _ _).mpr member)
  rw [read _ member] at result
  exact result

theorem generic_name_rank {Q order one : V}
    (trans : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, Refines order a b → Refines order b c → Refines order a c)
    (G : GroundGeneric Q (Refines order)) (refl : ∀ p ∈ Q, Refines order p p)
    (topIn : one ∈ Q) (top : ∀ p ∈ Q, Refines order p one) (α : Ordinal V)
    {x : V} (inside : x ∈ cumulativeLevel α.val) :
    letI := generic_extension_zf trans G refl topIn top
    (genericNameModel trans G refl).val x ∈ cumulativeLevel (check trans G refl one α.val) := by
  let := generic_extension_zf trans G refl topIn top
  let j := checkEmbedding trans G refl topIn top
  let β := (j.map_ordinal α.val α.ordinal).toOrdinal
  obtain ⟨F,filter⟩ := generic_filter_set trans G refl one
  rw [← nameValue_generic trans G refl topIn top filter x]
  exact value_rank F β _ (map_level_subset j α _ ((j.mem_iff _ _).mpr inside))

end OpenTuring.SetTheory.Forcing.RankForcing
