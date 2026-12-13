module
public import OpenTuring.Theory.I0.Iteration.Ultrapower.ClassMap
public import OpenTuring.Theory.I0.Iteration.Ultrapower.CarrierTheta
public import OpenTuring.SetTheory.Choice.OrdinalEnumeration
public import OpenTuring.Theory.I0.Iteration.Ultrapower.ClassRestrictions

public section


open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory OpenTuring.SetTheory.Choice
open OpenTuring.SetTheory.Graphs

open OpenTuring.SetTheory.Classes (ConstructiblePoint TransitiveClass)

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Elementary)
open OpenTuring.SetTheory.Coding.SetAssignments (at_iff_mem_kpair)
open OpenTuring.SetTheory.RelativeHierarchy
open OpenTuring.SetTheory.Graphs (relation_graph_exists value_of_entry functionGraphOver functionGraphOver_apply functionGraphOver_function)
open OpenTuring.SetTheory.Graphs (boundedRelationGraph boundedRelationGraph_reads)
open OpenTuring.SetTheory.Choice (compose_onto definable_ordinal_selector)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- In the ambient model with Choice, the first ordinal beyond the
carrier's surjective reach bounds every range indexed by that carrier. -/
theorem carrierTheta_bounds_carrier_ranges {X θ square f : V} (least : CarrierTheta X θ)
    (closed : OpenTuring.SetTheory.Rank.SuccClosed least.1.toOrdinal) (choice : V↓[ℒₛₑₜ] ⊧ Axiom.choice)
    (pairs : square ∈ (X ×ˢ X) ^ X) (ontoPairs : range square = X ×ˢ X) (function : f ∈ θ ^ X) :
    ∃ a ∈ θ, range f ⊆ a := by
  letI := IsFunction.of_mem function
  have succSmall (x : V) (hx : x ∈ X) : SetTheory.succ (value f x) ∈ θ := by
    obtain ⟨a, ha, entry⟩ := exists_of_mem_function function x hx
    rw [value_of_entry entry]
    exact closed (least.1.of_mem ha).toOrdinal ha
  let Pool := ℘ (X ×ˢ θ)
  let Charts (x g : V) := g ∈ SetTheory.succ (value f x) ^ X ∧ range g = SetTheory.succ (value f x)
  have chartsDef : ℒₛₑₜ-relation[V] Charts := by unfold Charts; definability
  let candidates := boundedRelationGraph X Pool Charts chartsDef
  have options (x g : V) : (⟨x, g⟩ₖ : V) ∈ candidates ↔ x ∈ X ∧ g ∈ Pool ∧ Charts x g :=
    boundedRelationGraph_reads
  have inhabited (x : V) (hx : x ∈ X) : x ∈ domain candidates := by
    rcases least.2.2 _ (succSmall x hx) with empty | ⟨g, gFn, gOnto⟩
    · exact (not_mem_empty (empty ▸ mem_succ_self (value f x))).elim
    · have inPool : g ∈ Pool := mem_power_iff.mpr fun p entry => by
        obtain ⟨t, ht, a, ha, rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function gFn p entry)
        exact mem_prod_iff.mpr ⟨t, ht, a, least.1.toIsTransitive.transitive _ (succSmall x hx) _ ha, rfl⟩
      exact mem_domain_of_kpair_mem ((options x g).mpr ⟨hx, inPool, gFn, gOnto⟩)
  obtain ⟨chosen, selected, unique⟩ := OpenTuring.SetTheory.Choice.choose_from_fibers choice candidates
  let Reads (p y : V) := ∃ g, (⟨kpair.π₁ p, g⟩ₖ : V) ∈ chosen ∧ (⟨kpair.π₂ p, y⟩ₖ : V) ∈ g
  have readsDef : ℒₛₑₜ-relation[V] Reads := by unfold Reads; definability
  have chart {x g : V} (hit : (⟨x, g⟩ₖ : V) ∈ chosen) : Charts x g :=
    ((options x g).mp (selected _ hit)).2.2
  have total (p : V) (hp : p ∈ X ×ˢ X) : ∃! y, Reads p y := by
    obtain ⟨x, hx, t, ht, rfl⟩ := mem_prod_iff.mp hp
    obtain ⟨g, atG, one⟩ := unique x (inhabited x hx)
    obtain ⟨a, edge, atA⟩ := exists_unique_of_mem_function (chart atG).1 t ht
    refine ⟨a, ⟨g, by simpa only [kpair.π₁_kpair] using atG, by simpa only [kpair.π₂_kpair] using edge⟩, ?_⟩
    rintro y ⟨h, atH, yEdge⟩
    rw [kpair.π₁_kpair] at atH
    rw [kpair.π₂_kpair, one _ atH] at yEdge
    exact atA y yEdge
  have bounded (p : V) (hp : p ∈ X ×ˢ X) (y : V) (read : Reads p y) : y ∈ θ := by
    obtain ⟨x, hx, t, _, rfl⟩ := mem_prod_iff.mp hp
    obtain ⟨g, atG, edge⟩ := read
    rw [kpair.π₁_kpair] at atG
    rw [kpair.π₂_kpair] at edge
    exact least.1.toIsTransitive.transitive _ (succSmall x hx) _ (mem_of_mem_functions (chart atG).1 edge).2
  obtain ⟨enumeration, ef, evaluates⟩ := relation_graph_exists (X ×ˢ X) θ Reads readsDef total bounded
  by_contra missing
  have reaches (a : V) (ha : a ∈ θ) : ∃ x ∈ X, a ∈ SetTheory.succ (value f x) := by
    by_contra none
    apply missing
    refine ⟨a, ha, fun b hb => ?_⟩
    obtain ⟨x, edge⟩ := mem_range_iff.mp hb
    obtain ⟨hx, hbθ⟩ := mem_of_mem_functions function edge
    have earlier : (least.1.of_mem hbθ).toOrdinal < (least.1.of_mem ha).toOrdinal := by
      apply lt_of_not_ge
      intro le
      apply none
      refine ⟨x, hx, ?_⟩
      rw [value_of_entry edge]
      rcases eq_or_lt_of_le le with same | below
      · exact mem_succ_iff.mpr (.inl (congrArg Ordinal.val same))
      · exact mem_succ_iff.mpr (.inr below)
    exact earlier
  have allOrdinals : range enumeration = θ := by
    apply mem_ext_iff.mpr
    intro a
    constructor
    · intro present
      obtain ⟨_, entry⟩ := mem_range_iff.mp present
      exact (mem_of_mem_functions ef entry).2
    · intro ha
      obtain ⟨x, hx, hit⟩ := reaches a ha
      obtain ⟨g, atG, _⟩ := unique x (inhabited x hx)
      obtain ⟨t, atA⟩ := mem_range_iff.mp ((chart atG).2.symm ▸ hit)
      have ht := (mem_of_mem_functions (chart atG).1 atA).1
      let p : V := ⟨x, t⟩ₖ
      have hp : p ∈ X ×ˢ X := mem_prod_iff.mpr ⟨x, hx, t, ht, rfl⟩
      exact mem_range_of_kpair_mem ((evaluates p hp a).mpr ⟨g,
        by simpa only [p, kpair.π₁_kpair] using atG, by simpa only [p, kpair.π₂_kpair] using atA⟩)
  exact least.2.1 (.inr ⟨compose square enumeration, compose_function pairs ef,
    compose_onto ef ontoPairs allOrdinals⟩)

/-- An increasing sequence cofinal in δ transfers the carrier-range
bound at its index ordinal to δ. -/
theorem carrier_ranges_bounded_at_clock {X θ δ clock T g : V} (ord : IsOrdinal θ) (nonempty : θ ≠ ∅)
    (indexBounds : ∀ f ∈ θ ^ X, ∃ i ∈ θ, range f ⊆ i)
    (sequence : clock ∈ δ ^ θ)
    (increasing : ∀ i ∈ θ, ∀ j ∈ θ, i ∈ j → value clock i ⊆ value clock j)
    (cofinal : ∀ a ∈ δ, ∃ i ∈ θ, a ∈ value clock i)
    (graph : g ∈ T ^ X) : ∃ b ∈ δ, range g ∩ δ ⊆ b := by
  letI := IsFunction.of_mem graph
  letI := IsFunction.of_mem sequence
  have zeroIn : (∅ : V) ∈ θ := by
    change (⊥ : Ordinal V) < ord.toOrdinal
    exact lt_of_le_of_ne bot_le (fun eq => nonempty (congrArg Ordinal.val eq).symm)
  let Hits (x i : V) := i ∈ θ ∧ value g x ∈ value clock i
  have hitsDef : ℒₛₑₜ-relation[V] Hits := by unfold Hits; definability
  obtain ⟨pick, pickDef, picks⟩ := definable_ordinal_selector Hits hitsDef
  let indices := functionGraphOver X pick pickDef
  have picksIn (x : V) : pick x ∈ θ := (picks x).elim (fun h => h.2.1.1) (fun h => h.2.symm ▸ zeroIn)
  have fn : indices ∈ θ ^ X := functionGraphOver_function _ _ _ _ (fun x _ => picksIn x)
  obtain ⟨i, hi, cutoff⟩ := indexBounds indices fn
  obtain ⟨b, hb, atB⟩ := exists_of_mem_function sequence i hi
  refine ⟨b, hb, fun y hy => ?_⟩
  obtain ⟨ran, inside⟩ := mem_inter_iff.mp hy
  obtain ⟨x, entry⟩ := mem_range_iff.mp ran
  have xIn := (mem_of_mem_functions graph entry).1
  have valueY := value_of_entry entry
  obtain ⟨j, hj, contains⟩ := cofinal y inside
  have found : ∃ z, IsOrdinal z ∧ Hits x z := ⟨j, ord.of_mem hj, hj, valueY.symm ▸ contains⟩
  have selected := (picks x).resolve_right (fun missing => missing.1 found)
  have assigned := (functionGraphOver_apply X pick pickDef x (pick x)).mpr ⟨xIn, rfl⟩
  have before : pick x ∈ i := cutoff _ (mem_range_of_kpair_mem assigned)
  have inB := increasing _ (picksIn x) _ hi before _ selected.2.1.2
  rw [valueY, value_of_entry atB] at inB
  exact inB

variable {height κ W X U graph : V} [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "Point" => ConstructiblePoint X

/-- If every carrier-sized range below a closed ordinal is bounded
there, then the proper ultrapower fixes the ordinal itself. -/
theorem Witness.fixes_ordinal_of_bounded_ranges (w : Witness height κ W X U graph)
    (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal) (δ : Point)
    (ordinal : IsOrdinal δ) (closedUnderMap : ∀ a ∈ δ, w.classMap a ∈ δ)
    (bounded : ∀ f : Representative X, ∃ a ∈ δ, range f.graph ∩ δ ⊆ a) : w.classMap δ = δ := by
  let j := w.classMap
  have elementary : Elementary (fun a b : Point => a ∈ b) j := w.classMap_elementary
  have imageOrdinal : IsOrdinal (j δ) := (SetTheoryMap.relation elementary IsOrdinal.defined ![δ]).mp ordinal
  have grows : δ.val ⊆ (j δ).val := w.ordinal_le_image ((TransitiveClass.ordinal_iff δ).mp ordinal).toOrdinal
    ((TransitiveClass.ordinal_iff (j δ)).mp imageOrdinal).toOrdinal (w.classMap_at δ)
  have imageIncluded : j δ ⊆ δ := by
    intro z hz
    obtain ⟨f, entry⟩ := w.proper_seed_generates closed z
    obtain ⟨a, ha, cutoff⟩ := bounded f
    have rangeMoves : j (range f.graph) = range (j f.graph) :=
      SetTheoryMap.preservesFunction elementary range.defined ![f.graph]
    have cutoffMoves : j (range f.graph ∩ δ) = range (j f.graph) ∩ j δ := by
      have mapped := SetTheoryMap.preservesFunction elementary inter.defined ![range f.graph, δ]
      change j (range f.graph ∩ δ) = j (range f.graph) ∩ j δ at mapped
      rwa [rangeMoves] at mapped
    have rangeHit : z ∈ range (j f.graph) := mem_range_of_kpair_mem ((at_iff_mem_kpair _ _ _).mp entry)
    have cropped : z ∈ j (range f.graph ∩ δ) := by rw [cutoffMoves]; exact mem_inter_iff.mpr ⟨rangeHit, hz⟩
    have inside : j (range f.graph ∩ δ) ⊆ j a := w.classMap_subset cutoff
    exact ordinal.toIsTransitive.transitive _ (closedUnderMap _ ha) _ (inside z cropped)
  exact Subtype.ext (subset_antisymm ((TransitiveClass.subset_iff (j δ) δ).mp imageIncluded) grows)

end OpenTuring.Theory.I0.Iteration
