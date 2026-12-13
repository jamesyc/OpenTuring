module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingWidthRegularClock

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Choice (definable_ordinal_selector)
open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing
open OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs
open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevel_mono mem_cumulativeLevel)
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem witness_hull (γ δ start : Ordinal V) (low : γ < δ) (base : start < δ)
    (pos : ⊥ < γ) (lim : OpenTuring.SetTheory.Rank.SuccClosed γ) (reg : RegularLength γ.val)
    (big : Iteration.Inaccessible δ.val) (closed : OpenTuring.SetTheory.Rank.SuccClosed δ)
    (R : V → V → Prop) (defined : ℒₛₑₜ-relation[V] R) :
    ∃ σ : Ordinal V, start < σ ∧ σ < δ ∧ OpenTuring.SetTheory.Rank.SuccClosed σ ∧
      (∀ a ∈ γ.val, ∀ f ∈ σ.val ^ a, ∃ b ∈ σ.val, range f ⊆ b) ∧
      ∀ x ∈ cumulativeLevel σ.val, (∃ y ∈ cumulativeLevel δ.val, R x y) →
        ∃ y ∈ cumulativeLevel σ.val, R x y := by
  obtain ⟨s,fn,above,moves⟩ := witness_clock γ δ start low base big closed R defined
  letI := IsFunction.of_mem fn
  have ords (x : V) (hx : x ∈ range s) := δ.ordinal.of_mem (range_subset_of_mem_function fn x hx)
  let σ := (IsOrdinal.sUnion ords).toOrdinal
  have ran (i : V) (hi : i ∈ γ.val) := mem_range_of_kpair_mem (function_value_entry fn hi)
  have enters (i : V) (hi : i ∈ γ.val) : value s i ∈ σ.val := by
    let j := (γ.ordinal.of_mem hi).toOrdinal.succ
    exact mem_sUnion_iff.mpr ⟨value s j.val,ran j.val (lim (γ.ordinal.of_mem hi).toOrdinal hi),(moves i hi j.val (lim (γ.ordinal.of_mem hi).toOrdinal hi) (mem_succ_self i)).1⟩
  have cofinal (x : V) (hx : x ∈ σ.val) : ∃ i ∈ γ.val, x ∈ value s i := by
    obtain ⟨z,hz,hx⟩ := mem_sUnion_iff.mp hx
    obtain ⟨i,edge⟩ := mem_range_iff.mp hz
    exact ⟨i,(mem_of_mem_functions fn edge).1,(value_of_entry edge).symm ▸ hx⟩
  obtain ⟨d,hd,cap⟩ := inaccessible_regular δ big γ.val low s fn
  have upper : σ ≤ (δ.ordinal.of_mem hd).toOrdinal := by
    intro x hx
    obtain ⟨z,hz,hx⟩ := mem_sUnion_iff.mp hx
    exact (δ.ordinal.of_mem hd).toIsTransitive.transitive z (cap z hz) x hx
  refine ⟨σ,σ.ordinal.toIsTransitive.transitive _ (enters _ pos) _ (above _ pos),upper.trans_lt hd,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,less⟩ := cofinal _ hx
    have le : x.succ ≤ (ords _ (ran i hi)).toOrdinal := by
      intro z hz
      rcases mem_succ_iff.mp hz with rfl | h
      · exact less
      · exact (ords _ (ran i hi)).toIsTransitive.transitive _ less _ h
    exact le.trans_lt (enters _ hi)
  · intro a ha f ff
    letI := IsFunction.of_mem ff
    let P (x i : V) := i ∈ γ.val ∧ value f x ∈ value s i
    have dP : ℒₛₑₜ-relation[V] P := by unfold P; definability
    obtain ⟨F,dF,choose⟩ := definable_ordinal_selector P dP
    have sel (x : V) (hx : x ∈ a) : P x (F x) := by
      obtain ⟨i,hi,h⟩ := cofinal _ (mem_of_mem_functions ff (function_value_entry ff hx)).2
      exact ((choose x).resolve_right fun no => no.1 ⟨i,γ.ordinal.of_mem hi,hi,h⟩).2.1
    let g := functionGraphOver a F dF
    have gg : g ∈ γ.val ^ a := functionGraphOver_function _ _ _ _ fun x hx => (sel x hx).1
    obtain ⟨k,hk,all⟩ := reg a ha g gg
    refine ⟨value s k,enters _ hk,fun y hy => ?_⟩
    obtain ⟨x,xy⟩ := mem_range_iff.mp hy
    have hx := (mem_of_mem_functions ff xy).1
    have early := all _ (mem_range_of_kpair_mem ((functionGraphOver_apply a F dF x _).mpr ⟨hx,rfl⟩))
    exact (value_of_entry xy) ▸ (ords _ (ran k hk)).toIsTransitive.transitive _
      (moves _ (sel x hx).1 k hk early).1 _ (sel x hx).2
  · intro x hx request
    obtain ⟨a,ha,sub⟩ := (mem_cumulativeLevel σ).mp hx
    obtain ⟨i,hi,atI⟩ := cofinal a ha
    let j := (γ.ordinal.of_mem hi).toOrdinal.succ
    have hj := lim (γ.ordinal.of_mem hi).toOrdinal hi
    obtain ⟨y,hy,yes⟩ := (moves i hi j.val hj (mem_succ_self i)).2 x
      ((mem_cumulativeLevel (ords _ (ran i hi)).toOrdinal).mpr ⟨a,atI,sub⟩) request
    exact ⟨y,cumulativeLevel_mono (show (ords _ (ran j.val hj)).toOrdinal ≤ σ from le_of_lt (enters _ hj)) y hy,yes⟩

end OpenTuring.SetTheory.Forcing
