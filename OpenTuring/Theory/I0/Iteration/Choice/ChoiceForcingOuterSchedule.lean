module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingRankGeneric
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingScheduleClosure

public section


open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Rank (SuccClosed)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing.Iteration
open OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Elementary)
open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevel_defines)
open OpenTuring.SetTheory.Coding.SetAssignments (at_defines at_iff_mem_kpair)
open OpenTuring.SetTheory.Graphs (atDef)
open RankGround OpenTuring.SetTheory.RankStage OpenTuring.SetTheory.RankStatement OpenTuring.SetTheory.Graphs OpenTuring.FirstOrder.MembershipFragment
attribute [local instance] OpenTuring.Theory.I0.Iteration.stageSetStructure
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private def stageRowDef : SetTheorySemisentence 4 := toFormula rowFormula.restrictTo

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem stageRow_defines : Defined (fun v : Fin 4 → V => evalIn (v 3) rowFormula ![v 0,v 1,v 2]) stageRowDef := by
  refine .mk fun v => ?_
  have params : Fin.snoc ![v 0,v 1,v 2] (v 3) = v := by
    funext i
    have cases : ∀ i : Fin 4, i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by decide
    rcases cases i with rfl | rfl | rfl | rfl <;> rfl
  rw [evalIn,params]
  exact toFormula_eval _ _

private def scheduleTableDef : SetTheorySemisentence 4 :=
  “W h D seed. !OpenTuring.SetTheory.Graphs.functionGraph W D h ∧
    ∀ i ∈ h, ∀ r ∈ D, !atDef W i r ↔ !stageRowDef r i seed D”

private def Table (W h D seed : V) : Prop :=
  W ∈ D ^ h ∧ ∀ i ∈ h, ∀ r ∈ D, (⟨i,r⟩ₖ : V) ∈ W ↔ evalIn D rowFormula ![r,i,seed]

private theorem table_defines : ℒₛₑₜ-relation₄[V] Table via scheduleTableDef := by
  exact .mk fun v => by simp [scheduleTableDef,Table,OpenTuring.SetTheory.Graphs.functionGraph_defines.iff,
    OpenTuring.SetTheory.Coding.SetAssignments.at_defines.iff,at_iff_mem_kpair,stageRow_defines.iff,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

/-- One outer set of rank at most λ contains all canonical rows of the
rank-ground recursion. Any outer elementary map fixing λ and the seed
fixes this table, including when λ is singular in the outer universe. -/
theorem outer_schedule (height : Ordinal V) (closed : SuccClosed height)
    [Nonempty (Points height)] [(Points height)↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (seed : Points height) :
    ∃ W ∈ cumulativeLevel height.succ.val, W ∈ cumulativeLevel height.val ^ height.val ∧
      (∀ (i : V) (hi : i ∈ height.val), value W i = (scheduleRow seed ⟨i,OpenTuring.SetTheory.Rank.ordinal_subset_level height _ hi⟩).val) ∧
      ∀ j : V → V, Elementary (· ∈ ·) j → j height.val = height.val → j seed.val = seed.val → j W = W := by
  let D := cumulativeLevel height.val
  let R (i r : V) := evalIn D rowFormula ![r,i,seed.val]
  have defR : ℒₛₑₜ-relation[V] R := by
    have test := stageRow_defines (V := V) |>.to_definable
    let slots : Fin 4 → (Fin 2 → V) → V := ![(fun e => e 1),(fun e => e 0),(fun _ => seed.val),(fun _ => D)]
    have defs (i : Fin 4) : (ℒₛₑₜ).DefinableFunction (slots i) := by
      have cases : ∀ i : Fin 4, i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by decide
      rcases cases i with rfl | rfl | rfl | rfl <;> dsimp [slots] <;> definability
    exact Definable.substitution (f := slots) test defs
  let W := boundedRelationGraph height.val D R defR
  have edges (i r : V) : (⟨i,r⟩ₖ : V) ∈ W ↔ i ∈ height.val ∧ r ∈ D ∧ R i r := boundedRelationGraph_reads
  let row (i : V) (hi : i ∈ height.val) := scheduleRow seed ⟨i,OpenTuring.SetTheory.Rank.ordinal_subset_level height i hi⟩
  have read (i : V) (hi : i ∈ height.val) (r : Points height) : R i r.val ↔ r = row i hi :=
    rank_schedule_row_read height seed r ⟨i,OpenTuring.SetTheory.Rank.ordinal_subset_level height i hi⟩
  have fn : W ∈ D ^ height.val := by
    apply mem_function.intro (fun _ hz => (mem_boundedRelationGraph.mp hz).1)
    intro i hi
    refine ⟨(row i hi).val,(edges _ _).mpr ⟨hi,(row i hi).property,(read i hi _).mpr rfl⟩,fun y hy => ?_⟩
    obtain ⟨_,inside,atY⟩ := (edges _ _).mp hy
    exact congrArg Subtype.val ((read i hi ⟨y,inside⟩).mp atY)
  have table : Table W height.val D seed.val := ⟨fn,fun i hi r hr => (edges _ _).trans (by simp only [hi,hr,true_and,R])⟩
  have small : W ∈ cumulativeLevel height.succ.val := by
    rw [OpenTuring.SetTheory.Rank.level_succ,mem_power_iff]
    intro p hp
    obtain ⟨i,hi,r,hr,rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function fn p hp)
    exact RelativeHierarchy.pair_at_limit height closed (OpenTuring.SetTheory.Rank.ordinal_subset_level height _ hi) hr
  letI := IsFunction.of_mem fn
  refine ⟨W,small,fn,fun i hi => value_of_entry ((edges _ _).mpr ⟨hi,(row i hi).property,(read i hi _).mpr rfl⟩),
    fun j elem hFix seedFix => ?_⟩
  have dFix : j D = D := (SetTheoryMap.preservesFunction elem cumulativeLevel_defines ![height.val]).trans (congrArg cumulativeLevel hFix)
  have mapped := (SetTheoryMap.relation elem table_defines ![W,height.val,D,seed.val]).mp table
  change Table (j W) (j height.val) (j D) (j seed.val) at mapped
  rw [hFix,dFix,seedFix] at mapped
  exact function_ext mapped.1 fn fun i hi r hr hit => (table.2 i hi r hr).mpr ((mapped.2 i hi r hr).mp hit)

end OpenTuring.SetTheory.Forcing.Iteration
