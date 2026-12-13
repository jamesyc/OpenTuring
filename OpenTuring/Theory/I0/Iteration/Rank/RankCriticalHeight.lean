module
public import OpenTuring.SetTheory.Coding.DecodedElementarity
public import OpenTuring.Theory.I0.Iteration.Limit.StageMaps
public import OpenTuring.Theory.I0.Iteration.Rank.RankCriticalOrbit

public section

open OpenTuring.SetTheory.Classes (RelativeConstructible base_in_class class_mem)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (ConstructiblePoint TransitiveClass)

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Elementary)
open OpenTuring.SetTheory.Coding.AssignmentCode (At Domain)
open OpenTuring.SetTheory.Coding.SetAssignments (CodedElementary restrictedGraph restrictedGraph_at)
open OpenTuring.SetTheory.Coding.SetElementarity (elementary_preserves_successor)
open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevel_mono)
open OpenTuring.SetTheory.RelativeHierarchy OpenTuring.SetTheory.RankStage
open OpenTuring.SetTheory.Rank (level_in_level)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "E" => (fun (a b : V) => a ∈ b)

private theorem nth_range {f : V} (seq : Seq f) (length : lh f = (ω : V)) (x : V) :
    x ∈ range f ↔ ∃ i ∈ (ω : V), x = znth f i := by
  constructor
  · intro h
    obtain ⟨i, entry⟩ := mem_range_iff.mp h
    exact ⟨i, length ▸ seq.lt_lh_of_mem entry, (seq.znth_eq_of_mem entry).symm⟩
  · rintro ⟨i, hi, rfl⟩
    exact mem_range_of_kpair_mem (seq.znth (length.symm ▸ hi))

/-- The supremum of the internal critical orbit is fixed by the rank
map. The constructible extension shifts the orbit by one step. -/
theorem rank_critical_sup_fixed (γ : Ordinal V) {code κ s : V}
    (orbit : CriticalOrbit (γ : V) κ code s) (inCarrier : s ∈ cumulativeLevel (γ.succ : V))
    {X : V} (carrier : X = cumulativeLevel (γ.succ : V))
    [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    {j : ConstructiblePoint X → ConstructiblePoint X}
    (elementary : Elementary (· ∈ ·) j)
    (natural : ∀ n ∈ (ω : ConstructiblePoint X), j n = n)
    (agrees : ∀ x : ConstructiblePoint X, x.val ∈ X → ∀ y, At E code x.val y ↔ y = (j x).val) :
    let sup := ⋃ˢ range s
    IsOrdinal sup ∧ sup ⊆ (γ : V) ∧ κ ∈ sup ∧ At E code sup sup := by
  let Point := ConstructiblePoint X
  let p : Point := ⟨s, class_mem (base_in_class X) (carrier.symm ▸ inCarrier)⟩
  have atNat (i : V) (hi : i ∈ (ω : V)) : znth s i ∈ (γ : V) := by
    exact (mem_of_mem_functions orbit.indexed (by
      have seq : Seq s := ⟨IsFunction.of_mem orbit.indexed, ω, domain_eq_of_mem_function orbit.indexed, inferInstance⟩
      exact seq.znth ((seq.lh_eq_of (domain_eq_of_mem_function orbit.indexed)).symm ▸ hi))).2
  have ambientSeq : Seq s := ⟨IsFunction.of_mem orbit.indexed, ω, domain_eq_of_mem_function orbit.indexed, inferInstance⟩
  have ambientLength : lh s = (ω : V) := ambientSeq.lh_eq_of (domain_eq_of_mem_function orbit.indexed)
  have localSeq : Seq p := (class_seq_iff p).mpr ambientSeq
  have localLength : lh p = (ω : Point) := Subtype.ext
    ((class_lh_val p).trans (ambientLength.trans ((TransitiveClass.omega_val (P := RelativeConstructible X) TransitiveClass.ContainsOmega.omega_mem)).symm))
  have omegaFixed : j (ω : Point) = (ω : Point) :=
    SetTheoryMap.preservesFunction elementary ω.defined (![] : Fin 0 → Point)
  have domainFixed : j (lh p) = lh p := localLength.symm ▸ omegaFixed
  obtain ⟨imageSeq, imageLen, imageAt⟩ := SetTheoryMap.sequence elementary localSeq domainFixed
    (fun i hi => natural i (localLength ▸ hi))
  have shifted (i : V) (hi : i ∈ (ω : V)) : znth (j p).val i = znth s (SetTheory.succ i) := by
    let slot : Point := ⟨i, class_mem (ω : Point).property (((TransitiveClass.omega_val (P := RelativeConstructible X) TransitiveClass.ContainsOmega.omega_mem)).symm ▸ hi)⟩
    have inOmega : slot ∈ (ω : Point) := by
      change slot.val ∈ (ω : Point).val
      rw [(TransitiveClass.omega_val TransitiveClass.ContainsOmega.omega_mem)]
      exact hi
    have inSlot : slot ∈ lh p := localLength.symm ▸ inOmega
    have pointVal := class_znth_val p slot
    have inX : (znth p slot).val ∈ X := by
      rw [pointVal]
      have grow := cumulativeLevel_mono (le_of_lt γ.lt_succ) (znth s i) (OpenTuring.SetTheory.Rank.ordinal_subset_level γ _ (atNat i hi))
      exact carrier.symm ▸ grow
    have next := (agrees (znth p slot) inX _).mp (pointVal.symm ▸ orbit.follows i hi)
    exact (class_znth_val (j p) slot).symm.trans ((congrArg Subtype.val (imageAt slot inSlot)).trans next.symm)
  have imageLength : lh (j p).val = (ω : V) :=
    (class_lh_val (j p)).symm.trans ((congrArg Subtype.val imageLen).trans
      ((class_lh_val p).trans ambientLength))
  have rangeImage : ⋃ˢ range (j p).val = ⋃ˢ range s := by
    have imageAmbient := (class_seq_iff (j p)).mp imageSeq
    apply mem_ext_iff.mpr
    intro x
    rw [mem_sUnion_iff, mem_sUnion_iff]
    constructor
    · rintro ⟨z, hz, hx⟩
      obtain ⟨i, hi, rfl⟩ := (nth_range imageAmbient imageLength z).mp hz
      exact ⟨_, (nth_range ambientSeq ambientLength _).mpr ⟨_, ω_succ_closed hi, rfl⟩, shifted i hi ▸ hx⟩
    · rintro ⟨z, hz, hx⟩
      obtain ⟨i, hi, rfl⟩ := (nth_range ambientSeq ambientLength z).mp hz
      have upper := IsOrdinal.of_mem (atNat (SetTheory.succ i) (ω_succ_closed hi))
      have later := upper.toIsTransitive.transitive (znth s i) (orbit.increasing i hi) x hx
      exact ⟨_, (nth_range imageAmbient imageLength _).mpr ⟨i, hi, rfl⟩, (shifted i hi).symm ▸ later⟩
  let sup := ⋃ˢ range s
  have ordRange (x : V) (hx : x ∈ range s) : IsOrdinal x := by
    obtain ⟨i, hi, rfl⟩ := (nth_range ambientSeq ambientLength x).mp hx
    exact IsOrdinal.of_mem (atNat i hi)
  have bounded : sup ⊆ (γ : V) := by
    intro x hx
    obtain ⟨a, ha, h⟩ := mem_sUnion_iff.mp hx
    obtain ⟨i, hi, rfl⟩ := (nth_range ambientSeq ambientLength a).mp ha
    exact γ.ordinal.toIsTransitive.transitive _ (atNat i hi) _ h
  have starts : κ ∈ sup := by
    have rises := orbit.increasing 0 zero_mem_ω
    rw [orbit.starts] at rises
    exact mem_sUnion_iff.mpr ⟨_, (nth_range ambientSeq ambientLength _).mpr ⟨_, ω_succ_closed zero_mem_ω, rfl⟩, rises⟩
  have supIn : sup ∈ X :=
    carrier.symm ▸ (OpenTuring.SetTheory.Rank.level_succ γ).symm ▸ mem_power_iff.mpr (subset_trans bounded (OpenTuring.SetTheory.Rank.ordinal_subset_level γ))
  let q : Point := ⋃ˢ range p
  have qVal : q.val = sup := by
    change (⋃ˢ range p).val = _
    rw [class_sUnion_val, class_range_val]
  have mapRange := SetTheoryMap.preservesFunction elementary range.defined ![p]
  have mapUnion := SetTheoryMap.preservesFunction elementary sUnion.defined ![range p]
  change j (range p) = range (j p) at mapRange
  change j (⋃ˢ range p) = ⋃ˢ j (range p) at mapUnion
  have supImage : (j q).val = sup := by
    change (j (⋃ˢ range p)).val = _
    rw [mapUnion, mapRange, class_sUnion_val, class_range_val]
    exact rangeImage
  have atSup : At E code q.val sup := (agrees q (qVal.symm ▸ supIn) sup).mpr supImage.symm
  rw [qVal] at atSup
  exact ⟨IsOrdinal.sUnion ordRange, bounded, starts, atSup⟩

/-- A fixed ordinal containing a moved point cannot lie below the least
height that supports a nontrivial double-successor rank embedding. -/
theorem least_rank_height (γ δ : Ordinal V) (closed : OpenTuring.SetTheory.Rank.SuccClosed γ)
    {code κ : V} (coded : CodedElementary (cumulativeLevel (γ.succ.succ : V)) code)
    (least : ∀ α : Ordinal V, α < γ → ∀ k : V, CodedElementary (cumulativeLevel (α.succ.succ : V)) k →
      ∀ x ∈ cumulativeLevel (α.succ.succ : V), At E k x x)
    (below : δ ≤ γ) (fixed : At E code (δ : V) (δ : V)) (inside : κ ∈ (δ : V))
    (changes : ¬At E code κ κ) : δ = γ := by
  rcases lt_or_eq_of_le below with small | same
  · exfalso
    let D := cumulativeLevel (γ.succ.succ : V)
    have transitive : IsTransitive D := OpenTuring.SetTheory.Rank.level_transitive γ.succ.succ
    have contained : cumulativeLevel (γ : V) ⊆ D :=
      cumulativeLevel_mono (le_of_lt (γ.lt_succ.trans γ.succ.lt_succ))
    have up : δ.succ.succ < γ := closed _ (closed _ small)
    obtain ⟨f, reads, elementary⟩ := coded.decoded_elementary
    have steps (a : Ordinal V) (ha : a < γ) (next : a.succ < γ) (fix : At E code (a : V) (a : V)) :
        At E code (a.succ : V) (a.succ : V) := by
      let n : Domain E D := ⟨a, contained _ (OpenTuring.SetTheory.Rank.ordinal_subset_level γ _ ha)⟩
      let m : Domain E D := ⟨a.succ, contained _ (OpenTuring.SetTheory.Rank.ordinal_subset_level γ _ next)⟩
      have old := (reads.at_iff n _).mp fix
      have preserve := elementary_preserves_successor transitive elementary m n rfl
      exact (reads.at_iff m _).mpr (preserve.trans (congrArg SetTheory.succ old))
    have fixedIndex := steps δ.succ (closed _ small) up (steps δ small (closed _ small) fixed)
    let S := cumulativeLevel (δ.succ.succ : V)
    have sin : S ∈ D := contained _ (level_in_level γ up)
    have fixedSet := rank_graph_preserves_levels γ closed coded up up fixedIndex
    let stage : Domain E D := ⟨S, sin⟩
    have stays : f stage = stage := Subtype.ext ((reads.at_iff stage _).mp fixedSet)
    have members : S ⊆ D := transitive.transitive S sin
    have images (x : V) (hx : x ∈ S) (y : V) (edge : At E code x y) : y ∈ S := by
      let p : Domain E D := ⟨x, members x hx⟩
      have h := (elementary.mem_iff p stage).mp hx
      change (f p).val ∈ (f stage).val at h
      rwa [stays, (reads.at_iff p y).mp edge] at h
    have localCode := coded.restrictGraph (OpenTuring.SetTheory.Rank.level_transitive δ.succ.succ) members sin fixedSet images
    have kIn := cumulativeLevel_mono (le_of_lt (δ.lt_succ.trans δ.succ.lt_succ)) κ
      (OpenTuring.SetTheory.Rank.ordinal_subset_level δ κ inside)
    have loop := least δ small (restrictedGraph code S) localCode κ kIn
    exact changes ((restrictedGraph_at _ _ _ _).mp loop).2.2
  · exact same

theorem least_rank_orbit (γ κ : Ordinal V) (closed : OpenTuring.SetTheory.Rank.SuccClosed γ)
    (naturals : (ω : V) ⊆ cumulativeLevel (γ : V)) {code : V}
    (coded : CodedElementary (cumulativeLevel (γ.succ.succ : V)) code)
    (least : ∀ α : Ordinal V, α < γ → ∀ k : V, CodedElementary (cumulativeLevel (α.succ.succ : V)) k →
      ∀ x ∈ cumulativeLevel (α.succ.succ : V), At E k x x)
    (below : κ < γ) (changes : ¬At E code (κ : V) (κ : V))
    (fixed : ∀ a ∈ (κ : V), At E code a a) {X : V} (carrier : X = cumulativeLevel (γ.succ : V))
    [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙] {j : ConstructiblePoint X → ConstructiblePoint X}
    (elementary : Elementary (· ∈ ·) j)
    (natural : ∀ n ∈ (ω : ConstructiblePoint X), j n = n)
    (agrees : ∀ x : ConstructiblePoint X, x.val ∈ X → ∀ y, At E code x.val y ↔ y = (j x).val) :
    ∃ s ∈ cumulativeLevel (γ.succ : V), CriticalOrbit (γ : V) (κ : V) code s ∧ ⋃ˢ range s = (γ : V) := by
  obtain ⟨s, inCarrier, orbit⟩ := rank_critical_orbit γ κ closed naturals coded below changes fixed
  obtain ⟨ordinal, within, inside, unchanged⟩ :=
    rank_critical_sup_fixed γ orbit inCarrier carrier elementary natural agrees
  have equal := least_rank_height γ ordinal.toOrdinal closed coded least within unchanged inside changes
  exact ⟨s, inCarrier, orbit, congrArg Ordinal.val equal⟩

end OpenTuring.Theory.I0.Iteration
