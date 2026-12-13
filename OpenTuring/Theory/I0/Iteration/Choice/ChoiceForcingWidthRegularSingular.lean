module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingWidthRegularLimit

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Choice (compose_onto definable_ordinal_selector)
open OpenTuring.SetTheory.Graphs (function_value_entry)
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing
open OpenTuring.Theory.I0.Iteration
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem singular_index_bound (γ κ θ : Ordinal V) (low : κ < γ) {c s : V}
    (clock : c ∈ γ.val ^ κ.val) (cofinal : ∀ i ∈ γ.val, ∃ n ∈ κ.val, i ∈ value c n)
    (short : ∀ a ∈ γ.val, ∀ f ∈ θ.val ^ a, ∃ b ∈ θ.val, range f ⊆ b)
    (fn : s ∈ θ.val ^ γ.val) : ∃ b ∈ θ.val, range s ⊆ b := by
  letI := IsFunction.of_mem clock
  letI := IsFunction.of_mem fn
  let P (n b : V) := b ∈ θ.val ∧ ∀ i ∈ value c n, value s i ∈ b
  obtain ⟨F,dF,choose⟩ := definable_ordinal_selector P (by unfold P; definability)
  have atN (n : V) (hn : n ∈ κ.val) : P n (F n) := by
    have idx := (mem_of_mem_functions clock (function_value_entry clock hn)).2
    have d : ℒₛₑₜ-function₁[V] (value s) := by definability
    have g := functionGraphOver_function (value c n) θ.val (value s) d (fun i hi =>
      (mem_of_mem_functions fn (function_value_entry fn (γ.ordinal.toIsTransitive.transitive _ idx _ hi))).2)
    obtain ⟨b,hb,cap⟩ := short _ idx _ g
    have hit : P n b := ⟨hb,fun i hi => cap _ (mem_range_of_kpair_mem
      ((functionGraphOver_apply _ _ d i _).mpr ⟨hi,rfl⟩))⟩
    exact ((choose n).resolve_right fun no => no.1 ⟨b,θ.ordinal.of_mem hb,hit⟩).2.1
  have bounds := functionGraphOver_function κ.val θ.val F dF (fun n hn => (atN n hn).1)
  obtain ⟨b,hb,cap⟩ := short _ low _ bounds
  refine ⟨b,hb,fun y hy => ?_⟩
  obtain ⟨i,iy⟩ := mem_range_iff.mp hy
  obtain ⟨n,hn,covers⟩ := cofinal i (mem_of_mem_functions fn iy).1
  have small := cap _ (mem_range_of_kpair_mem ((functionGraphOver_apply _ _ dF n _).mpr ⟨hn,rfl⟩))
  exact (value_of_entry iy) ▸ (θ.ordinal.of_mem hb).toIsTransitive.transitive _ small _ ((atN n hn).2 i covers)

namespace MembershipEndEmbedding
open OpenTuring.SetTheory.MembershipEndEmbedding
variable {W : Type} [SetStructure W] [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (j : MembershipEndEmbedding V W)
local notation "J" => j.toEmbedding

/-- To prove regularity of the old successor at a singular limit it
suffices to bound maps with domains strictly below the limit. -/
theorem _root_.OpenTuring.SetTheory.MembershipEndEmbedding.successor_regular_of_short_bounds (γ κ : Ordinal V) (low : κ < γ) {s : V}
    (clock : s ∈ γ.val ^ κ.val) (cofinal : ∀ i ∈ γ.val, ∃ n ∈ κ.val, i ∈ value s n)
    (bounds : ∀ a ∈ γ.val, ∀ f ∈ J (Iteration.successorCardinal γ.val) ^ J a,
      ∃ b ∈ J (Iteration.successorCardinal γ.val), range f ⊆ b) :
    RegularLength (J (Iteration.successorCardinal γ.val)) := by
  let θ := Iteration.successorCardinal γ.val
  have least := Iteration.successorCardinal_spec γ.val
  let g := (j.map_ordinal γ.val γ.ordinal).toOrdinal
  let k := (j.map_ordinal κ.val κ.ordinal).toOrdinal
  let t := (j.map_ordinal θ least.1).toOrdinal
  have lift := j.map_function clock
  letI := IsFunction.of_mem clock
  letI := IsFunction.of_mem lift
  have cofinal' (i : W) (hi : i ∈ g.val) : ∃ n ∈ k.val, i ∈ value (J s) n := by
    obtain ⟨i,hGround,rfl⟩ := (j.mem_image _ _).mp hi
    obtain ⟨n,hn,lt⟩ := cofinal i hGround
    have edge := (j.edge_iff s n _).mpr (function_value_entry clock hn)
    exact ⟨J n,(j.mem_iff _ _).mpr hn,(value_of_entry edge).symm ▸ (j.mem_iff _ _).mpr lt⟩
  have short (a : W) (ha : a ∈ g.val) : ∀ f ∈ t.val ^ a, ∃ b ∈ t.val, range f ⊆ b := by
    obtain ⟨a,hGround,rfl⟩ := (j.mem_image _ _).mp ha
    exact bounds a hGround
  intro a ha f ff
  obtain ⟨a,hGround,rfl⟩ := (j.mem_image _ _).mp ha
  rcases least.2.2 a hGround with rfl | ⟨e,ef,onto⟩
  · have z : (0 : V) ∈ θ := least.1.toIsTransitive.transitive _
      (Iteration.ordinal_lt_successorCardinal γ) _ (lt_of_le_of_lt bot_le low)
    refine ⟨J 0,(j.mem_iff _ _).mpr z,fun y hy => ?_⟩
    obtain ⟨x,xIn⟩ := mem_range_iff.mp hy
    exact (j.image_empty _ (mem_of_mem_functions ff xIn).1).elim
  · have cover := j.map_onto ef onto
    have joined := compose_function (j.map_function ef) ff
    obtain ⟨b,hb,cap⟩ := singular_index_bound g k t ((j.mem_iff _ _).mpr low) lift cofinal' short joined
    have same := compose_onto (mem_function_range_of_mem_function ff) cover rfl
    exact ⟨b,hb,same ▸ cap⟩

end MembershipEndEmbedding
end OpenTuring.SetTheory.Forcing
