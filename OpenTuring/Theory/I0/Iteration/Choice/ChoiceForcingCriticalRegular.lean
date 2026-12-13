module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingSmallDomains
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.RankGraphTransfer
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.RankHistoryNames

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing.RankForcing

open OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Formula)
open OpenTuring.SetTheory.Coding.AssignmentCode (Domain)
open OpenTuring.SetTheory.Coding.SetAssignments (PreservesSatisfaction at_iff_mem_kpair)
open OpenTuring.SetTheory.Rank (cumulativeLevel mem_cumulativeLevel)
open InverseReflection (edgeDef edge_bounded edge_defines bex_bound ball_bound imp_bound)
open OpenTuring.SetTheory.RankStage OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "Point" => Domain (fun a b : V => a ∈ b)

private def boundedRange : SetTheorySemisentence 3 :=
  “κ α f. ∃ b ∈ κ, ∀ i ∈ α, ∀ y ∈ κ, !edgeDef f i y → y ∈ b”

private theorem boundedRange_bounded : ℬ[∈, ℒₛₑₜ].Closure boundedRange := by
  have edge := edge_bounded
  unfold boundedRange
  repeat' first | (solve | apply Bounding.Closure.rew; assumption) | apply bex_bound | apply ball_bound |
    apply imp_bound | exact Bounding.Closure.rel _ _

private theorem boundedRange_eval (v : Fin 3 → V) : boundedRange.Evalb v ↔
    ∃ b ∈ v 0, ∀ i ∈ v 1, ∀ y ∈ v 0, (⟨i,y⟩ₖ : V) ∈ v 2 → y ∈ b := by
  simp [boundedRange,edge_defines.iff,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

/-- A short ground function into the critical ordinal is bounded.
In the target, its image is bounded by the old critical ordinal,
since the map fixes all indices and all original values. -/
theorem reflected_critical_regular (b θ μ : Ordinal V) (closed : OpenTuring.SetTheory.Rank.SuccClosed b)
    (mb : μ < b) {e : V}
    (fn : e ∈ cumulativeLevel θ.val ^ cumulativeLevel b.val)
    (pres : PreservesSatisfaction (cumulativeLevel b.val) (cumulativeLevel θ.val) e)
    (move : μ.val ∈ value e μ.val) (fixed : ∀ y ∈ cumulativeLevel μ.val, value e y = y) :
    RegularLength μ.val := by
  let B := cumulativeLevel b.val
  let T := cumulativeLevel θ.val
  let j (x : Point B) : Point T := ⟨value e x.val,(mem_of_mem_functions fn (function_value_entry fn x.property)).2⟩
  have elem {n : Nat} (φ : Formula n) (v : Fin n → Point B) :=
    OpenTuring.SetTheory.formula_eval_of_coded_map pres φ v (j ∘ v) (fun i => (at_iff_mem_kpair _ _ _).mpr (function_value_entry fn (v i).property))
  intro α hα f ff
  let m : Point B := ⟨μ.val,OpenTuring.SetTheory.Rank.ordinal_subset_level b _ mb⟩
  let a : Point B := ⟨α,(OpenTuring.SetTheory.Rank.level_transitive b).transitive m.val m.property _ hα⟩
  obtain ⟨δ,hδ,sub⟩ := (mem_cumulativeLevel b).mp (product_in_limit b closed a.property m.property)
  let g : Point B := ⟨f,(mem_cumulativeLevel b).mpr ⟨δ,hδ,subset_trans (subset_prod_of_mem_function ff) sub⟩⟩
  have read := elementarity_bounded (OpenTuring.SetTheory.Rank.level_transitive b) (OpenTuring.SetTheory.Rank.level_transitive θ) j elem boundedRange boundedRange_bounded ![m,a,g]
  have fixedOrd (i : V) (hi : i ∈ μ.val) := fixed i (OpenTuring.SetTheory.Rank.ordinal_subset_level μ _ hi)
  have target := elementarity_functions (OpenTuring.SetTheory.Rank.level_transitive b) (OpenTuring.SetTheory.Rank.level_transitive θ) j elem g a m ff
  letI := IsFunction.of_mem target
  have bounded : ∃ β ∈ (j m).val, ∀ i ∈ (j a).val, ∀ y ∈ (j m).val, (⟨i,y⟩ₖ : V) ∈ (j g).val → y ∈ β := by
    refine ⟨μ.val,move,?_⟩
    intro i hi y _ edge
    change i ∈ value e α at hi
    rw [fixedOrd _ hα] at hi
    have im := μ.ordinal.toIsTransitive.transitive _ hα _ hi
    have z := function_value_entry ff hi
    have hz := (mem_of_mem_functions ff z).2
    let u : Point B := ⟨i,(OpenTuring.SetTheory.Rank.level_transitive b).transitive a.val a.property _ hi⟩
    let v : Point B := ⟨value f i,(OpenTuring.SetTheory.Rank.level_transitive b).transitive m.val m.property _ hz⟩
    have old := elementarity_edge (OpenTuring.SetTheory.Rank.level_transitive b) (OpenTuring.SetTheory.Rank.level_transitive θ) j elem g u v z
    change (⟨value e i,value e (value f i)⟩ₖ : V) ∈ (j g).val at old
    rw [fixedOrd _ im,fixedOrd _ hz] at old
    exact ((value_of_entry old).symm.trans (value_of_entry edge)) ▸ hz
  obtain ⟨β,hβ,all⟩ := (boundedRange_eval _).mp (read.mpr ((boundedRange_eval _).mpr bounded))
  refine ⟨β,hβ,fun y hy => ?_⟩
  obtain ⟨i,hit⟩ := mem_range_iff.mp hy
  obtain ⟨hi,hm⟩ := mem_of_mem_functions ff hit
  exact all i hi y hm hit

/-- A regular critical ordinal above one is successor closed. A
one-term chart at any member produces a strictly larger bound. -/
theorem regular_length_succ_closed (μ : Ordinal V) (one : (1 : V) ∈ μ.val)
    (reg : RegularLength μ.val) : OpenTuring.SetTheory.Rank.SuccClosed μ := by
  intro β hb
  let f := functionGraphOver (1 : V) (fun _ => β.val) (by definability)
  have ff : f ∈ μ.val ^ (1 : V) := functionGraphOver_function _ _ _ _ (fun _ _ => hb)
  obtain ⟨δ,hδ,bound⟩ := reg 1 one f ff
  have hit : β.val ∈ δ := bound _ (mem_range_of_kpair_mem ((functionGraphOver_apply _ _ _ (0 : V) _).mpr ⟨by simp,rfl⟩))
  exact lt_of_le_of_lt (Ordinal.subset_succ_iff.mpr (show β < (μ.ordinal.of_mem hδ).toOrdinal from hit))
    (show (μ.ordinal.of_mem hδ).toOrdinal < μ from hδ)

end OpenTuring.SetTheory.Forcing.RankForcing
