module
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.WidthPolicy

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.MembershipEndEmbedding
open OpenTuring.Theory.I0.Iteration
open OpenTuring.SetTheory.Forcing
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.OrdinalChoice
variable {V W : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable [SetStructure W] [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (j : MembershipEndEmbedding V W)
local notation "J" => j.toEmbedding

theorem map_onto {f X Y : V} (fn : f ∈ Y ^ X) (onto : range f = Y) :
    range (J f) = J Y := by
  refine mem_ext_iff.mpr fun y => ⟨range_subset_of_mem_function (j.map_function fn) y,fun hy => ?_⟩
  obtain ⟨z,hz,rfl⟩ := (j.mem_image _ _).mp hy
  obtain ⟨x,xy⟩ := mem_range_iff.mp (onto.symm ▸ hz)
  exact mem_range_of_kpair_mem ((j.edge_iff f x z).mpr xy)

/-- A shorter ground cofinal clock upgrades all shorter DC to DC at the
checked singular limit, and then to all lengths below its old successor. -/
theorem short_choice_at_singular_successor (κ γ : Ordinal V) (low : κ < γ)
    {s : V} (fn : s ∈ γ.val ^ κ.val)
    (cofinal : ∀ i ∈ γ.val, ∃ n ∈ κ.val, i ∈ value s n)
    (short : ∀ x ∈ J γ.val, HistoryChoice x) :
    ∀ b ∈ J (Iteration.successorCardinal γ.val), HistoryChoice b := by
  let g := (j.map_ordinal γ.val γ.ordinal).toOrdinal
  let k := (j.map_ordinal κ.val κ.ordinal).toOrdinal
  have lifted := j.map_function fn
  letI := IsFunction.of_mem fn
  letI := IsFunction.of_mem lifted
  have dc : HistoryChoice g.val := by
    intro Y
    apply choice_at_cofinal_height k g lifted _ (short _ ((j.mem_iff _ _).mpr low)) (fun a ha => short _ ha Y)
    intro i hi
    obtain ⟨i,hGround,rfl⟩ := (j.mem_image _ γ.val).mp hi
    obtain ⟨n,hn,lt⟩ := cofinal i hGround
    have hn' := (j.mem_iff _ _).mpr hn
    have edge := (j.edge_iff s n _).mpr (function_value_entry fn hn)
    refine ⟨J n,hn',?_⟩
    rw [value_of_entry edge]
    exact (j.map_ordinal _ (γ.ordinal.of_mem (mem_of_mem_functions fn (function_value_entry fn hn)).2)).toIsTransitive.transitive _ ((j.mem_iff _ _).mpr lt)
  intro b hb
  obtain ⟨b,hGround,rfl⟩ := (j.mem_image _ _).mp hb
  have θ := Iteration.successorCardinal_spec γ.val
  rcases θ.2.2 b hGround with rfl | ⟨f,ff,onto⟩
  · change HistoryChoice (J ∅)
    rw [j.map_empty]
    exact dc.mono (bot_le : (⊥ : Ordinal W) ≤ g)
  · apply history_choice_of_length_surjection g (j.map_ordinal b (θ.1.of_mem hGround)).toOrdinal (j.map_function ff) _ dc
    exact j.map_onto ff onto

end OpenTuring.SetTheory.MembershipEndEmbedding
