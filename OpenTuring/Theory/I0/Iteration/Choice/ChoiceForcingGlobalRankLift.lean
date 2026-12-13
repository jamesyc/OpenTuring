module
public import OpenTuring.SetTheory.Forcing.ElementaryLift
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingLiftedGraph
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingSmallRankNames
public import OpenTuring.SetTheory.Classes.Coded.WordCodes

public section


open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing.RankForcing
open OpenTuring.Theory.I0.Iteration
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Elementary)
open OpenTuring.SetTheory.Coding.SetAssignments (PreservesSatisfaction at_iff_mem_kpair)
open OpenTuring.SetTheory.Coding.FormulaWords
open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevel_mono)
open OpenTuring.SetTheory.RelativeHierarchy OpenTuring.SetTheory.Graphs
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A coded restriction of a global elementary map preserves satisfaction
for all internal words. Numeric normalization bounds the words by Vω+1. -/
theorem coded_global_restriction {j : V → V} (elementary : Elementary (· ∈ ·) j) {D g : V}
    (fixD : j D = D) (gf : g ∈ D ^ D) (rep : ∀ x ∈ D, value g x = j x)
    (fixed : ∀ x ∈ cumulativeLevel (Ordinal.ω (V := V)).succ.val, j x = x) : PreservesSatisfaction D D g := by
  let ωr := Ordinal.ω (V := V)
  have fn (n : V) (hn : n ∈ (ω : V)) := fixed n (cumulativeLevel_mono ωr.lt_succ.le n (OpenTuring.SetTheory.Rank.ordinal_subset_level ωr _ hn))
  intro w wf i hi args tuple images reads
  obtain ⟨u,hu,_,_,_,_,truth⟩ := formula_word_in_carrier ωr (fun _ h => ω_succ_closed h) (OpenTuring.SetTheory.Rank.ordinal_subset_level ωr) wf
  have iNat := (show IsTransitive (ω : V) from inferInstance).transitive _ wf.2.1 _ hi
  have natural : lh args ∈ (ω : V) := tuple.2.1.symm ▸ (wf.2.2 i hi).1
  obtain ⟨mapped,len,each⟩ := SetTheoryMap.sequence elementary tuple.1 (fn _ natural)
    (fun k hk => fn k ((show IsTransitive (ω : V) from inferInstance).transitive _ natural _ hk))
  letI := IsFunction.of_mem gf
  have same : images = j args := by
    apply reads.sequence.lh_ext mapped (reads.length.trans len.symm)
    intro k y z ky kz
    have ki := reads.length ▸ reads.sequence.lt_lh_of_mem ky
    have old := (at_iff_mem_kpair _ _ _).mp (reads.each k ki)
    have eq := (value_of_entry old).symm.trans (rep _ (tuple.2.2 _ (mem_range_of_kpair_mem (tuple.1.znth ki))))
    exact (reads.sequence.znth_eq_of_mem ky).symm.trans (eq.trans ((each k ki).symm.trans (mapped.znth_eq_of_mem kz)))
  have transfer := SetTheoryMap.relation elementary (satisfies_defines (V := V)) ![D,u,i,args]
  change Satisfies D u i args ↔ Satisfies (j D) (j u) (j i) (j args) at transfer
  rw [fixD,fixed _ hu,fn i iNat,←same] at transfer
  exact (truth D i args).symm.trans (transfer.trans (truth D i images))

/-- The values of Vλ-names form the full generic Vλ when the ground
rank has cofinally many regular limits containing the forcing. -/
theorem full_rank_pool {Q order one : V}
    (trans : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, Refines order a b → Refines order b c → Refines order a c)
    (G : GroundGeneric Q (Refines order)) (refl : ∀ p ∈ Q, Refines order p p)
    (topIn : one ∈ Q) (top : ∀ p ∈ Q, Refines order p one)
    (h : Ordinal V) (supply : ∀ b ∈ h.val, ∃ μ : Ordinal V, b ∈ μ.val ∧ μ < h ∧
      OpenTuring.SetTheory.Rank.SuccClosed μ ∧ RegularLength μ.val ∧ Q ∈ cumulativeLevel μ.val) :
    letI := generic_extension_zf trans G refl topIn top
    (genericNameModel trans G refl).val (cumulativeLevel h.val ×ˢ Q) = cumulativeLevel (check trans G refl one h.val) := by
  letI := generic_extension_zf trans G refl topIn top
  let N := genericNameModel trans G refl
  let j := checkEmbedding trans G refl topIn top
  apply mem_ext_iff.mpr
  intro x
  rw [N.full_name]
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact generic_name_rank trans G refl topIn top h ha
  · intro hx
    obtain ⟨b,hb,sub⟩ := (OpenTuring.SetTheory.Rank.mem_cumulativeLevel (j.map_ordinal h.val h.ordinal).toOrdinal).mp hx
    obtain ⟨a,ha,rfl⟩ := (j.mem_image_iff b h.val).mp hb
    obtain ⟨μ,am,mh,cl,reg,q⟩ := supply a ha
    have inμ := (OpenTuring.SetTheory.Rank.mem_cumulativeLevel (j.map_ordinal μ.val μ.ordinal).toOrdinal).mpr
      ⟨_,(j.mem_iff a μ.val).mpr am,sub⟩
    obtain ⟨v,hv,eq⟩ := generic_rank_small_name trans G refl topIn top μ cl reg q x inμ
    exact ⟨v,cumulativeLevel_mono mh.le _ hv,eq⟩

end OpenTuring.SetTheory.Forcing.RankForcing
