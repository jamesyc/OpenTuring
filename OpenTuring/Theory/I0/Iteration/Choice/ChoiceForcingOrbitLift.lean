module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingGlobalRankLift
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingReflectingCardinals

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing.RankForcing
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Elementary)
open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevel_mono cumulativeLevel_defines)
open OpenTuring.Theory.I0.Iteration OpenTuring.SetTheory.Graphs
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Small forcing under the original critical point preserves its
rank reflection. The full class map lifts on names, so its generic
rank restriction acts on every internally finite satisfaction word. -/
theorem small_forcing_at_critical {height critical s : V} {j : V → V}
    (elem : Elementary (· ∈ ·) j) (orbit : ClassOrbit height critical s j) (seq : Seq s)
    (ωsmall : (ω : V) ∈ critical) (cl : OpenTuring.SetTheory.Rank.SuccClosed orbit.criticalOrdinal.toOrdinal)
    (reg : RegularLength critical) {Q order one : V} (q : Q ∈ cumulativeLevel critical) (o : order ∈ cumulativeLevel critical)
    (supply : ∀ b ∈ height, ∃ μ : Ordinal V, b ∈ μ.val ∧ μ.val ∈ height ∧
      OpenTuring.SetTheory.Rank.SuccClosed μ ∧ RegularLength μ.val ∧ Q ∈ cumulativeLevel μ.val)
    (trans : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, Refines order a b → Refines order b c → Refines order a c)
    (G : GroundGeneric Q (Refines order)) (refl : ∀ p ∈ Q, Refines order p p)
    (topIn : one ∈ Q) (top : ∀ p ∈ Q, Refines order p one) :
    letI := generic_extension_zf trans G refl topIn top
    ReflectsRanks (check trans G refl one height) (check trans G refl one critical) := by
  letI := generic_extension_zf trans G refl topIn top
  let N := genericNameModel trans G refl
  let c := checkEmbedding trans G refl topIn top
  let f := c.toEmbedding
  let κ := orbit.criticalOrdinal.toOrdinal
  let h := orbit.heightOrdinal.toOrdinal
  let μ := (c.map_ordinal critical orbit.criticalOrdinal).toOrdinal
  let δ := (c.map_ordinal height orbit.heightOrdinal).toOrdinal
  have fixedQ := orbit.fixed _ q
  have fixedO := orbit.fixed _ o
  have fixP (p : V) (hp : p ∈ Q) := orbit.fixed p ((OpenTuring.SetTheory.Rank.level_transitive κ).transitive Q q p hp)
  have master (p : V) (hp : G.holds p) : G.holds (j p) := (fixP p (G.condition _ hp)).symm ▸ hp
  let L := genericLift trans G refl j elem fixedQ fixedO master
  have lifted : Elementary (· ∈ ·) L := genericLift_elementary trans G refl j elem fixedQ fixedO master
  have checks (x : V) : L (f x) = f (j x) := genericLift_check trans G refl j elem fixedQ fixedO master (fixP one topIn) x
  have vals (x : V) : L (N.val x) = N.val (j x) := genericLift_mk trans G refl j elem fixedQ fixedO master x
  have fix (x : GenericExtension trans G refl) (hx : x ∈ cumulativeLevel μ.val) : L x = x := by
    obtain ⟨a,ha,rfl⟩ := generic_rank_small_name trans G refl topIn top κ cl reg q x hx
    exact (vals a).trans (congrArg N.val (orbit.fixed _ ha))
  have heightFix : L δ.val = δ.val := (checks _).trans (congrArg f orbit.fixedHeight)
  have levelFix : L (cumulativeLevel δ.val) = cumulativeLevel δ.val :=
    (SetTheoryMap.preservesFunction lifted cumulativeLevel_defines ![δ.val]).trans (congrArg cumulativeLevel heightFix)
  obtain ⟨g,gf,_,rep⟩ := orbit.lowerGraph
  have pool : N.val (cumulativeLevel height ×ˢ Q) = cumulativeLevel δ.val := full_rank_pool trans G refl topIn top h supply
  obtain ⟨g',good,each⟩ := N.graph_of_name_map gf (fun a ha b hb eq => by
    rw [rep a ha,rep b hb,← vals,← vals,eq])
  have typed : g' ∈ cumulativeLevel δ.val ^ cumulativeLevel δ.val := (congrArg (fun D => g' ∈ D ^ D) pool).mp good
  letI := IsFunction.of_mem typed
  have acts (x : GenericExtension trans G refl) (hx : x ∈ cumulativeLevel δ.val) : value g' x = L x := by
    obtain ⟨a,ha,rfl⟩ := (N.full_name _ x).mp ((congrArg (fun t => x ∈ t) pool).mpr hx)
    exact (value_of_entry (each a ha)).trans ((congrArg N.val (rep a ha)).trans (vals a).symm)
  have naturals : (ω : GenericExtension trans G refl) ∈ μ.val := c.map_omega ▸ (c.mem_iff _ _).mpr ωsmall
  have finite : (Ordinal.ω (V := GenericExtension trans G refl)).succ ≤ μ := Ordinal.subset_succ_iff.mpr naturals
  have coded := coded_global_restriction lifted levelFix typed acts (fun x hx => fix x (cumulativeLevel_mono finite x hx))
  have read (i : V) : znth (f s) (f i) = f (znth s i) := (c.map_znth seq i).symm
  have initial : znth (f s) 0 = μ.val := by
    have zero : f (0 : V) = (0 : GenericExtension trans G refl) := c.map_empty
    exact (congrArg (znth (f s)) zero).symm.trans ((read 0).trans (congrArg f orbit.first))
  have shift (n : GenericExtension trans G refl) (hn : n ∈ (ω : GenericExtension trans G refl)) : L (znth (f s) n) = znth (f s) (succ n) := by
    obtain ⟨i,hi,rfl⟩ := (c.mem_image_iff n (ω : V)).mp ((congrArg (fun t => n ∈ t) c.map_omega).mpr hn)
    rw [read,checks,orbit.shift i hi,← c.map_succ,read]
  have cofinal (x : GenericExtension trans G refl) (hx : x ∈ δ.val) : ∃ i ∈ (ω : GenericExtension trans G refl), x ∈ znth (f s) i := by
    obtain ⟨b,hb,rfl⟩ := (c.mem_image_iff x height).mp hx
    obtain ⟨i,hi,less⟩ := orbit.cofinal b hb
    exact ⟨f i,c.map_omega ▸ (c.mem_iff _ _).mpr hi,(read i).symm ▸ (c.mem_iff _ _).mpr less⟩
  intro cut low t tδ μt A ht
  exact rank_capture_of_critical_orbit δ μ rfl ((c.mem_iff _ _).mpr orbit.below) typed coded
    lifted acts fix initial shift cofinal low (δ.ordinal.of_mem tδ).toOrdinal μt tδ ht

end OpenTuring.SetTheory.Forcing.RankForcing
