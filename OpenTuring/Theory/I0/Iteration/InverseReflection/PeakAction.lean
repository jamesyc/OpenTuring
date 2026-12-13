module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingReflectingCardinals
public import OpenTuring.Theory.I0.Iteration.InverseReflection.Policy
public import OpenTuring.Theory.I0.Iteration.InverseReflection.TailSupply

public section

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.Theory.I0.Iteration.InverseReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Elementary)

open OpenTuring.SetTheory.Classes (relativeConstructibleStage relativeConstructibleStage_defines)
open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevel_defines cumulativeLevel_mono mem_cumulativeLevel)
open OpenTuring.SetTheory.Classes (relativeConstructibleStageDef)
open OpenTuring.SetTheory.Coding.SetAssignments (CodedElementary)
open OpenTuring.Theory.I0.Iteration OpenTuring.SetTheory.Graphs
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The set restriction of the class map to a peak reserve carries the
critical point, rank action, and full internal orbit of the class map. -/
theorem peak_action_from_orbit {S C W H κ orbit g : V} {j : V → V}
    (elem : Elementary (· ∈ ·) j) (data : ClassOrbit H κ orbit j)
    (closed : OpenTuring.SetTheory.Rank.SuccClosed data.heightOrdinal.toOrdinal)
    (seq : Seq orbit) (len : lh orbit = (ω : V))
    (rank : W = cumulativeLevel H) (power : C = ℘ W)
    (tr : IsTransitive S) (cS : C ∈ S)
    (fn : g ∈ S ^ S) (coded : CodedElementary S g) (reads : ∀ x ∈ S, value g x = j x)
    (extent : ∀ x ∈ H, x ⊆ j x) :
    CriticalFactor S κ g ∧ FactorAction (value g) W C H orbit ∅ κ := by
  let height := data.heightOrdinal.toOrdinal
  let crit := data.criticalOrdinal.toOrdinal
  have trW : IsTransitive W := rank.symm ▸ OpenTuring.SetTheory.Rank.level_transitive height
  have inC (x : V) (hx : x ∈ W) : x ∈ C := power.symm ▸ mem_power_iff.mpr (trW.transitive x hx)
  have intoS (x : V) (hx : x ∈ W) : x ∈ S := tr.transitive C cS x (inC x hx)
  have lowS (x : V) (hx : x ∈ H) : x ∈ S := intoS x (rank.symm ▸ OpenTuring.SetTheory.Rank.ordinal_subset_level height x hx)
  have wS : W ∈ S := tr.transitive C cS W (power.symm ▸ self_mem_power W)
  have hS : H ∈ S := tr.transitive C cS H (power.symm ▸ mem_power_iff.mpr (rank.symm ▸ OpenTuring.SetTheory.Rank.ordinal_subset_level height))
  have kS := lowS κ data.below
  have rankAction (x : V) : j (cumulativeLevel x) = cumulativeLevel (j x) :=
    SetTheoryMap.preservesFunction elem cumulativeLevel_defines ![x]
  have wFixed : j W = W := by rw [rank,rankAction,data.fixedHeight]
  have cFixed : j C = C := by
    rw [power,(show j (℘ W) = ℘ (j W) from SetTheoryMap.preservesFunction elem SetTheory.power.defined ![W]),wFixed]
  have fW := (reads W wS).trans wFixed
  have inH (x : V) (hx : x ∈ H) : j x ∈ H := data.fixedHeight ▸ (elem.mem_iff x H).mp hx
  have ord (x : V) (hx : x ∈ H) : IsOrdinal (j x) := data.heightOrdinal.of_mem (inH x hx)
  have span : ⋃ˢ range orbit = H := by
    apply mem_ext_iff.mpr
    intro x
    constructor
    · intro h
      obtain ⟨u,ur,xu⟩ := mem_sUnion_iff.mp h
      obtain ⟨n,e⟩ := mem_range_iff.mp ur
      have hn := len ▸ seq.lt_lh_of_mem e
      have uH : u ∈ H := (seq.znth_eq_of_mem e) ▸ data.stages n hn
      exact data.heightOrdinal.toIsTransitive.transitive _ uH _ xu
    · intro xH
      obtain ⟨n,hn,xn⟩ := data.cofinal x xH
      exact mem_sUnion_iff.mpr ⟨_,mem_range_of_kpair_mem (seq.znth (len.symm ▸ hn)),xn⟩
  have moves := moves_above_critical elem data.heightOrdinal seq len data.first data.shift span ord extent
  have lowerFix (x : V) (hx : x ∈ cumulativeLevel κ) : value g x = x := by
    have xW : x ∈ W := rank.symm ▸ cumulativeLevel_mono (show crit ≤ height from le_of_lt data.below) x hx
    exact (reads x (intoS x xW)).trans (data.fixed x hx)
  have critical : CriticalFactor S κ g := by
    refine ⟨data.criticalOrdinal,fn,coded,?_,fun u hu => lowerFix u (OpenTuring.SetTheory.Rank.ordinal_subset_level crit u hu),lowerFix⟩
    rw [reads _ kS]
    intro eq
    have rises := data.rises
    rw [eq] at rises
    exact mem_irrefl κ rises
  refine ⟨critical,fW,(reads C cS).trans cFixed,(reads H hS).trans data.fixedHeight,
    fun _ h => (not_mem_empty h).elim,?_,?_,?_,?_⟩
  · intro x hx
    rw [reads x (intoS x hx)]
    exact wFixed ▸ (elem.mem_iff x W).mp hx
  · intro x hx
    obtain ⟨u,uH,xu⟩ := (mem_cumulativeLevel height).mp (rank ▸ hx)
    let d := (data.heightOrdinal.of_mem uH).toOrdinal
    have vH : d.succ.val ∈ H := closed d (show d < height from uH)
    let y := cumulativeLevel d.succ.val
    have yW : y ∈ W := rank.symm ▸ (mem_cumulativeLevel height).mpr ⟨_,vH,subset_refl _⟩
    have xy : x ∈ y := by
      change x ∈ cumulativeLevel d.succ.val
      rw [OpenTuring.SetTheory.Rank.level_succ d]
      exact mem_power_iff.mpr xu
    have grow : d.succ ≤ (ord _ vH).toOrdinal := extent _ vH
    refine ⟨y,yW,?_⟩
    rw [reads y (intoS y yW),rankAction]
    exact cumulativeLevel_mono grow x xy
  · intro x hx
    have rankW : cumulativeLevel x ∈ W := rank.symm ▸ (mem_cumulativeLevel height).mpr ⟨x,hx,subset_refl _⟩
    rw [reads x (lowS x hx),reads _ (intoS _ rankW),rankAction]
    exact ⟨inH x hx,extent x hx,moves x hx,rfl⟩
  · intro i hi
    rw [reads _ (lowS _ (data.stages i hi)),data.shift i hi]

@[expose] noncomputable def peakNames (W C H κ orbit : V) : V :=
  ⟨⟨W,C⟩ₖ,⟨H,⟨κ,orbit⟩ₖ⟩ₖ⟩ₖ

def peakActionTest : SetTheorySemisentence 2 :=
  “t names. ∃ rows pair p g lc rc W C H tail κ orbit S z,
    !kpair.dfn t rows pair ∧ !kpair.dfn pair p g ∧ !kpair.dfn names lc rc ∧
    !kpair.dfn lc W C ∧ !kpair.dfn rc H tail ∧ !kpair.dfn tail κ orbit ∧
    !relativeConstructibleStageDef S C p ∧ !isEmpty z ∧
    !criticalFactorDef S κ g ∧ !actionDef g κ W C H orbit z”

theorem peakActionTest_eval (h p g W C H κ orbit : V) :
    peakActionTest.Evalb ![(⟨h,⟨p,g⟩ₖ⟩ₖ : V),peakNames W C H κ orbit] ↔
      CriticalFactor (relativeConstructibleStage C p) κ g ∧ FactorAction (value g) W C H orbit ∅ κ := by
  have empty : Defined (fun v : Fin 1 → V => v 0 = ∅) isEmpty :=
    .mk fun v => by simpa [isEmpty,SetTheory.IsEmpty] using (isEmpty_iff_eq_empty (x := v 0))
  simp [peakActionTest,peakNames,kpair.defined.iff,kpair_iff,relativeConstructibleStage_defines.iff,
    empty.iff,criticalFactor_defines.iff,action_defines.iff,Matrix.comp_vecCons',Function.comp_def,
    Matrix.vec_single_eq_const]

end OpenTuring.Theory.I0.Iteration.InverseReflection
