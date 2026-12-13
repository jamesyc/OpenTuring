module
public import OpenTuring.SetTheory.Classes.TransitiveClassStages
public import OpenTuring.Theory.I0.Iteration.InverseReflection.LocalRoot
public import OpenTuring.Theory.I0.Iteration.InverseReflection.Stages

public section

open OpenTuring.SetTheory.Classes (relativeConstructibleStage stage_zero stages_subset stages_transitive)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory OpenTuring.SetTheory.Choice
open OpenTuring.SetTheory.Classes (TransitiveClass)
open OpenTuring.SetTheory.Graphs

open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint class_zf)

namespace OpenTuring.Theory.I0.Iteration.InverseReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Formula)
open OpenTuring.SetTheory.Coding.SetAssignments (CodedElementary)

open OpenTuring.Theory.I0.Iteration OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.RelativeHierarchy
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem ladder_sup {φ : Formula 2} {C a h θ b : V} (ladder : ChartLadder φ C a h) (ordA : IsOrdinal a)
    (ordθ : IsOrdinal θ) (bound : range h ⊆ b) (bθ : b ∈ θ) :
    IsOrdinal (⋃ˢ range h) ∧ ⋃ˢ range h ∈ θ ∧ (⋃ˢ range h) ≠ ∅ ∧ ∀ n ∈ (ω : V), znth h n ∈ ⋃ˢ range h := by
  have indexOrd : ∀ n ∈ (ω : V), IsOrdinal (znth h n) := by
    apply naturalNumber_induction (fun n => IsOrdinal (znth h n)) (by definability)
    · rw [ladder.2.2.1]; exact ordA
    · intro n hn _
      exact (ladder.2.2.2 n hn).1.1.1
  have ordered : IsOrdinal (⋃ˢ range h) := IsOrdinal.sUnion (fun v hv => by
    obtain ⟨i,hit⟩ := mem_range_iff.mp hv
    exact ladder.1.znth_eq_of_mem hit ▸ indexOrd i (ladder.2.1 ▸ ladder.1.lt_lh_of_mem hit))
  have coverage (i : V) (hi : i ∈ (ω : V)) : znth h i ∈ ⋃ˢ range h :=
    mem_sUnion_iff.mpr ⟨_,mem_range_of_kpair_mem (ladder.1.znth (ladder.2.1.symm ▸ ω_succ_closed hi)),
      (ladder.2.2.2 i hi).1.1.2.1⟩
  have le : ordered.toOrdinal ≤ (ordθ.of_mem bθ).toOrdinal := by
    intro z hz
    obtain ⟨y,hy,zy⟩ := mem_sUnion_iff.mp hz
    exact (ordθ.of_mem bθ).toIsTransitive.transitive y (bound y hy) z zy
  exact ⟨ordered,lt_of_le_of_lt le (show (ordθ.of_mem bθ).toOrdinal < ordθ.toOrdinal from bθ),
    fun e => not_mem_empty (e ▸ coverage 0 zero_mem_ω),coverage⟩

/-- A fixed peak containing the reserve ladder's domains also has the
chosen finite stage theory and an actual coded restriction of the proper
map. This is the datum that can travel through ordinary compactness. -/
theorem _root_.OpenTuring.Theory.I0.Iteration.Witness.fixed_peak_embedding {height κ W X U seed : V} (w : Witness height κ W X U seed)
    (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal) (φ : Formula 2) :
    letI := class_zf X
    let Point := ConstructiblePoint X
    let C := basePoint X
    OpenTuring.SetTheory.Choice.PointedDC Point → ∀ θ a : Point, CarrierTheta C θ → a ∈ θ → a ≠ ∅ → w.classMap a = a →
      (∀ b ∈ θ, b ≠ ∅ → φ.eval (· ∈ ·) ![C,b]) →
      ∃ h p : Point, ChartLadder φ C a h ∧ w.classMap h = h ∧ (∀ i ∈ (ω : Point), znth h i ∈ p) ∧
        p ∈ θ ∧ w.classMap p = p ∧ StageTest φ C (⋃ˢ range h) p ∧
        let d := relativeConstructibleStage C p
        ∃ g ∈ d ^ d, CodedElementary d g ∧ (∀ x ∈ d, value g x = w.classMap x) ∧ (g ↾ (⋃ˢ C)).val = seed := by
  letI := class_zf X
  let Point := ConstructiblePoint X
  let C := basePoint X
  dsimp only
  intro dc θ a least small nz fix all
  obtain ⟨h,ladder,hFix,slot,b,bθ,bound⟩ := w.fixed_chart_ladder closed φ dc θ a least small nz fix all
  let sup := ⋃ˢ range h
  obtain ⟨ord,sθ,positive,below⟩ := ladder_sup ladder (least.1.of_mem small) least.1 bound bθ
  have mapRange : w.classMap (range h) = range (w.classMap h) := SetTheoryMap.preservesFunction w.classMap_elementary range.defined ![h]
  have supFix : w.classMap sup = sup := by
    have law : w.classMap sup = ⋃ˢ (w.classMap (range h)) := SetTheoryMap.preservesFunction w.classMap_elementary sUnion.defined ![range h]
    rwa [mapRange,hFix] at law
  obtain ⟨h',steps,h'Fix,slots,_⟩ := w.fixed_chart_ladder closed φ dc θ sup least sθ positive supFix all
  let p := znth h' 1
  have index : LeastStep φ C sup p := by
    have step := steps.2.2.2 0 zero_mem_ω
    rw [steps.2.2.1] at step
    exact step
  have pθ : p ∈ θ := by
    obtain ⟨v,hv,lies⟩ := next_chart_below_theta φ w.heightOrdinal.toOrdinal closed w.naturals_below_height w.carrier θ least
      sup sθ positive (all sup sθ positive)
    rcases le_or_gt index.1.1.1.toOrdinal lies.1.1.toOrdinal with le | gt
    · exact lt_of_le_of_lt le (show lies.1.1.toOrdinal < least.1.toOrdinal from hv)
    · exact (index.2 v gt lies).elim
  have pf : w.classMap p = p := slots 1 (ofNat_mem_ω 1)
  refine ⟨h,p,ladder,hFix,fun i hi => index.1.1.1.toIsTransitive.transitive sup index.1.1.2.1 _ (below i hi),
    pθ,pf,index.1.2,?_⟩
  let d := relativeConstructibleStage C p
  have fixed := fixes_constructible_stage w.classMap_elementary w.classMap_carrier pf
  let α := ((TransitiveClass.ordinal_iff p).mp index.1.1.1).toOrdinal
  let δ := w.heightOrdinal.toOrdinal
  have tr : IsTransitive X := w.carrier.symm ▸ OpenTuring.SetTheory.Rank.level_transitive δ.succ
  have name : d.val = relativeConstructibleStage X p.val :=
    TransitiveClass.stage_val_at_ambient_ordinal C tr (OpenTuring.SetTheory.Classes.ordinal_in_class X) α
  have contained : X ⊆ d.val := by
    rw [name]
    have base : X ∈ relativeConstructibleStage X (∅ : V) := (stage_zero X).symm ▸
      TransitiveClosure.self_subset_transClosure (x := ({X} : V)) X (by simp)
    exact (stages_transitive X α).transitive X (stages_subset X (bot_le : (⊥ : Ordinal V) ≤ α) X base)
  obtain ⟨θ',_,other,_,_,_,_,_,cover⟩ := w.theta_and_restrictions closed
  have same := (carrierTheta_exists_unique C).unique other least
  rw [same] at cover
  have available : ∃ t g, OpenTuring.SetTheory.Classes.RelativeConstructible X g ∧ Restricts X U d.val t g := name.symm ▸ cover α pθ
  exact w.internal_stage_restriction d fixed contained available

end OpenTuring.Theory.I0.Iteration.InverseReflection
