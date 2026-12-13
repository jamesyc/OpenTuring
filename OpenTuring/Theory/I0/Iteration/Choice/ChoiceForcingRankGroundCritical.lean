module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingRankGroundClosure

@[expose] public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.Theory.I0.Iteration.RankGround
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Elementary)
open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevel_defines)
open OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.RankStage
attribute [local instance] OpenTuring.Theory.I0.Iteration.stageSetStructure

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {j : V → V} (elem : Elementary (· ∈ ·) j) (κ : Ordinal V)
variable (rises : κ.val ∈ j κ.val) (fix : ∀ x ∈ cumulativeLevel κ.val, j x = x)

include elem rises fix in
theorem critical_closed : OpenTuring.SetTheory.Rank.SuccClosed κ := by
  apply (OpenTuring.SetTheory.Rank.succ_or_closed κ).resolve_left
  rintro ⟨δ,same⟩
  have inside : δ < κ := same.symm ▸ δ.lt_succ
  have fixed := fix δ.val ((OpenTuring.SetTheory.Rank.ordinal_mem_level_iff δ κ).mpr inside)
  have image : j (succ δ.val) = succ (j δ.val) := SetTheoryMap.preservesFunction elem succ.defined ![δ.val]
  have eq : j κ.val = κ.val := by rw [same]; exact image.trans (congrArg succ fixed)
  rw [eq] at rises
  exact mem_irrefl κ.val rises

include elem rises fix in
theorem omega_below_critical : Ordinal.ω (V := V) < κ := by
  have zero : j (∅ : V) = ∅ := by
    have pred : Defined (fun v : Fin 1 → V => v 0 = ∅) isEmpty :=
      .mk fun v => by simpa [isEmpty,SetTheory.IsEmpty] using (isEmpty_iff_eq_empty (x := v 0))
    exact (SetTheoryMap.relation elem pred ![∅]).mp rfl
  have nonempty : IsNonempty κ.val := ne_empty_iff_isNonempty.mp fun eq => by
    have same : j κ.val = κ.val := eq.symm ▸ zero
    rw [same] at rises
    exact mem_irrefl _ rises
  have close := critical_closed elem κ rises fix
  have inductiveSet : IsInductive κ.val :=
    ⟨IsOrdinal.empty_mem_iff_nonempty.mpr nonempty,fun n hn => close (κ.ordinal.of_mem hn).toOrdinal hn⟩
  rcases IsOrdinal.subset_iff.mp inductiveSet.ω_subset with eq | member
  · have omegaFixed : j (ω : V) = ω := SetTheoryMap.preservesFunction elem ω.defined ![]
    have same : j κ.val = κ.val := eq ▸ omegaFixed
    rw [same] at rises
    exact False.elim (mem_irrefl _ rises)
  · exact member

include elem rises fix in
/-- The image of a function on a small set is fixed pointwise, and
its entire range is fixed as a set. Being bounded by V_κ below jκ
reflects to being an element of V_κ itself. -/
theorem critical_range (A g : V) (small : A ∈ cumulativeLevel κ.val) (fn : g ∈ cumulativeLevel κ.val ^ A) :
    range g ∈ cumulativeLevel κ.val := by
  let T := cumulativeLevel κ.val
  have fixA := fix A small
  have typed : j g ∈ (j T) ^ A := by
    have power : j (T ^ A) = (j T) ^ (j A) := SetTheoryMap.preservesFunction elem function.defined ![T,A]
    rw [← fixA,← power]
    exact (elem.mem_iff _ _).mp fn
  let := IsFunction.of_mem fn
  let := IsFunction.of_mem typed
  have same : j (range g) = range g := by
    have image : j (range g) = range (j g) := SetTheoryMap.preservesFunction elem range.defined ![g]
    rw [image]
    apply mem_ext_iff.mpr
    intro z
    constructor
    · intro hz
      obtain ⟨u,edge⟩ := mem_range_iff.mp hz
      have hu := (mem_of_mem_functions typed edge).1
      have key := fix u ((OpenTuring.SetTheory.Rank.level_transitive κ).transitive A small u hu)
      have old := function_value_entry fn hu
      have vFixed := fix (value g u) (mem_of_mem_functions fn old).2
      have funVal : j (value g u) = value (j g) (j u) := SetTheoryMap.preservesFunction elem value.defined ![g,u]
      have eq : z = value g u := (value_of_entry edge).symm.trans ((key ▸ funVal).symm.trans vFixed)
      exact eq.symm ▸ mem_range_of_kpair_mem old
    · intro hz
      have fixed := fix z (range_subset_of_mem_function fn z hz)
      exact image ▸ fixed ▸ (elem.mem_iff z (range g)).mp hz
  have jOrd : IsOrdinal (j κ.val) := (SetTheoryMap.relation elem IsOrdinal.defined ![κ.val]).mp κ.ordinal
  have rank : j T = cumulativeLevel (j κ.val) := SetTheoryMap.preservesFunction elem cumulativeLevel_defines ![κ.val]
  apply (elem.mem_iff _ _).mpr
  rw [same,rank]
  exact (OpenTuring.SetTheory.Rank.mem_cumulativeLevel jOrd.toOrdinal).mpr ⟨κ.val,rises,range_subset_of_mem_function fn⟩

include elem rises fix in
theorem bounded_ordinal_range (A : V) (small : A ∈ cumulativeLevel κ.val) {g : V} (fn : g ∈ κ.val ^ A) :
    ∃ b ∈ κ.val, range g ⊆ b := by
  have typed := mem_function_of_mem_function_of_subset fn (OpenTuring.SetTheory.Rank.ordinal_subset_level κ)
  obtain ⟨b,hb,sub⟩ := (OpenTuring.SetTheory.Rank.mem_cumulativeLevel κ).mp (critical_range elem κ rises fix A g small typed)
  let β := (κ.ordinal.of_mem hb).toOrdinal
  refine ⟨b,hb,fun z hz => ?_⟩
  let δ := (κ.ordinal.of_mem (range_subset_of_mem_function fn z hz)).toOrdinal
  exact (OpenTuring.SetTheory.Rank.ordinal_mem_level_iff δ β).mp (sub z hz)

include elem rises fix in
theorem critical_bounds_rank_maps (β : Ordinal V) (below : β < κ) {g : V}
    (fn : g ∈ κ.val ^ cumulativeLevel β.val) : ∃ b ∈ κ.val, range g ⊆ b :=
  bounded_ordinal_range elem κ rises fix _ (OpenTuring.SetTheory.Rank.level_in_level κ below) fn

include elem rises fix in
theorem critical_zf [Nonempty (Points κ)] : (Points κ)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 :=
  zf_of_ranges κ (critical_closed elem κ rises fix) (omega_below_critical elem κ rises fix)
    (fun a ha g fn => critical_range elem κ rises fix a g ha fn)

end OpenTuring.Theory.I0.Iteration.RankGround
