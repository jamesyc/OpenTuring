module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingWidthRegularProduct

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Choice (compose_onto)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing
open OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Collapse
open OpenTuring.SetTheory.Rank (cumulativeLevel)
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Failure of strong inaccessibility at a limit of inaccessible cutoffs yields an ordinal-indexed short cofinal clock. -/
theorem clock_of_not_inaccessible (γ : Ordinal V) (pos : ⊥ < γ)
    (supply : ∀ a : Ordinal V, a < γ → ∃ ν : Ordinal V, a < ν ∧ ν < γ ∧ Iteration.Inaccessible ν.val)
    (failure : ¬Iteration.Inaccessible γ.val) :
    ∃ κ : Ordinal V, κ < γ ∧ ∃ s ∈ γ.val ^ κ.val, ∀ i ∈ γ.val, ∃ n ∈ κ.val, i ∈ value s n := by
  classical
  obtain ⟨ν,_,nγ,nBig⟩ := supply ⊥ pos
  have inf := γ.ordinal.toIsTransitive.transitive _ nγ _ nBig.2.1
  have bad : ¬∀ β ∈ γ.val, ∀ f ∈ γ.val ^ cumulativeLevel β, ∃ b ∈ γ.val, range f ⊆ b :=
    fun h => failure ⟨γ.ordinal,inf,h⟩
  push Not at bad
  obtain ⟨β,hβ,f,fn,escapes⟩ := bad
  let D := cumulativeLevel β
  obtain ⟨μ,bμ,mγ,big⟩ := supply (γ.ordinal.of_mem hβ).toOrdinal hβ
  have small : D ∈ cumulativeLevel μ.val := OpenTuring.SetTheory.Rank.level_in_level μ bμ
  let S := range f
  let ord (y : V) (hy : y ∈ S) : Ordinal V :=
    ⟨y,γ.ordinal.of_mem (range_subset_of_mem_function fn y hy)⟩
  have wf : InternallyWellFounded S (fun a b : V => a ∈ b) := by
    intro Z _ pop
    letI := pop
    exact SetTheory.foundation Z
  have linear (a : V) (ha : a ∈ S) (b : V) (hb : b ∈ S) : a ∈ b ∨ a = b ∨ b ∈ a := by
    rcases lt_trichotomy (ord a ha) (ord b hb) with lt | eq | gt
    · exact .inl lt
    · exact .inr (.inl (congrArg Ordinal.val eq))
    · exact .inr (.inr gt)
  obtain ⟨κ,g,c⟩ := ordinal_collapse_of_well_order S (fun a b : V => a ∈ b) (by definability) wf linear
  have joined := compose_function (mem_function_range_of_mem_function fn) c.function
  have fills : range (compose f g) = κ.val := compose_onto c.function rfl c.onto
  have short : κ ≤ μ := le_of_not_gt fun lt => by
    apply small_graph_misses big small (IsFunction.of_mem joined)
    intro v hv
    obtain ⟨x,xv⟩ := mem_range_iff.mp (fills.symm ▸ κ.ordinal.toIsTransitive.transitive _ lt _ hv)
    exact ⟨x,(mem_of_mem_functions joined xv).1,xv⟩
  obtain ⟨sf,onto⟩ := c.reverseChart
  have fwd := mem_function_of_mem_function_of_subset sf (range_subset_of_mem_function fn)
  letI := IsFunction.of_mem fwd
  refine ⟨κ,short.trans_lt mγ,_,fwd,fun i hi => ?_⟩
  obtain ⟨v,iv,vγ,_⟩ := supply (γ.ordinal.of_mem hi).toOrdinal hi
  have out : ∃ y ∈ range f, y ∉ v.val := by
    by_contra! bounded
    exact (escapes v.val vγ) bounded
  obtain ⟨y,ys,miss⟩ := out
  have inY : i ∈ y := (show (γ.ordinal.of_mem hi).toOrdinal < v from iv).trans_le
    (le_of_not_gt (show ¬ord y ys < v from miss))
  change y ∈ S at ys
  obtain ⟨x,xy⟩ := mem_range_iff.mp (onto.symm ▸ ys)
  exact ⟨x,(mem_of_mem_functions sf xy).1,(value_of_entry xy).symm ▸ inY⟩

end OpenTuring.SetTheory.Forcing
