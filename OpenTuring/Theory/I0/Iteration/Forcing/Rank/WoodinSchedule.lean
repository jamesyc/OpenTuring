module
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.WidthPolicy

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Graphs (function_value_entry)
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing.Iteration
open OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

@[expose] noncomputable def stageRecord (stage ν μ flag : V) : V :=
  (⟨stage,(⟨ν,(⟨μ,flag⟩ₖ : V)⟩ₖ : V)⟩ₖ : V)

@[expose] noncomputable def priorCutoffs (h : V) := posets (orders h)
@[expose] noncomputable def priorWidths (h : V) := posets (orders (orders h))
@[expose] noncomputable def flags (h : V) := orders (orders (orders h))

@[expose] def DirectAt (i sup : V) : Prop := i ≠ ∅ ∧ i ≠ SetTheory.succ (⋃ˢ i) ∧ Inaccessible sup

noncomputable def directFlag (i sup : V) : V := by
  classical
  exact if DirectAt i sup then ({∅} : V) else ∅

theorem directFlag_ne_iff (i sup : V) : directFlag i sup ≠ ∅ ↔ DirectAt i sup := by
  classical
  by_cases h : DirectAt i sup <;> simp [directFlag,h]

private def flagDef : SetTheorySemisentence 3 :=
  “flag i sup. ∃ u s z, !sUnion.dfn u i ∧ !succ.dfn s u ∧ !isEmpty z ∧
    (((i ≠ z ∧ i ≠ s ∧ !inaccessibleDef sup) ∧ !singleton.dfn flag z) ∨
      (¬(i ≠ z ∧ i ≠ s ∧ !inaccessibleDef sup) ∧ flag = z))”

private theorem empty_spec : Defined (fun e : Fin 1 → V => e 0 = ∅) isEmpty :=
  .mk fun e => by simpa [isEmpty,SetTheory.IsEmpty] using (isEmpty_iff_eq_empty (x := e 0))

private theorem flag_defines : ℒₛₑₜ-function₂[V] directFlag via flagDef := by
  classical
  refine .mk fun e => ?_
  by_cases h : DirectAt (e 1) (e 2)
  · simp [flagDef,empty_spec.iff,sUnion.defined.iff,succ.defined.iff,singleton.defined.iff,inaccessible_defines.iff,
      directFlag,h,h.1,h.2.1,h.2.2,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]
  · have no : ¬(e 1 ≠ ∅ ∧ e 1 ≠ SetTheory.succ (⋃ˢ e 1) ∧ Inaccessible (e 2)) := h
    simp [flagDef,empty_spec.iff,sUnion.defined.iff,succ.defined.iff,singleton.defined.iff,inaccessible_defines.iff,
      directFlag,h,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]
    simp only [← ne_empty_iff_isNonempty]
    tauto

/-- Include an index in the support requirement precisely when it was
marked direct; use the newly computed mark for the current last index. -/
noncomputable def cutSet (h i flag : V) : V :=
  sep (SetTheory.succ i) (fun c => (c ∈ i ∧ value (flags h) c ≠ ∅) ∨ (c = i ∧ flag ≠ ∅)) (by definability)

theorem cutSet_reads (h i flag c : V) : c ∈ cutSet h i flag ↔ (c ∈ i ∧ value (flags h) c ≠ ∅) ∨ (c = i ∧ flag ≠ ∅) := by
  rw [cutSet,mem_sep_iff]
  exact ⟨And.right,fun law => ⟨law.elim (fun h => mem_succ_iff.mpr (.inr h.1)) (fun h => h.1.symm ▸ mem_succ_self i),law⟩⟩

private def cutSetDef : SetTheorySemisentence 4 :=
  “C h i flag. ∃ a b f, !ordersDef a h ∧ !ordersDef b a ∧ !ordersDef f b ∧ ∀ c, c ∈ C ↔
    ((c ∈ i ∧ ∃ x, !value.dfn x f c ∧ ¬!isEmpty x) ∨ (c = i ∧ ¬!isEmpty flag))”

private theorem cutSet_defines : ℒₛₑₜ-function₃[V] cutSet via cutSetDef := by
  refine .mk fun e => ?_
  rw [mem_ext_iff]
  simp [cutSetDef,empty_spec.iff,orders_defines.iff,value.defined.iff,flags,cutSet_reads,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

@[expose] noncomputable def scheduleStep (seed h : V) : V :=
  let i := domain h
  let previous := priorCutoffs h
  let flag := directFlag i (⋃ˢ range previous)
  let cuts := cutSet h i flag
  let γ := widthAt seed previous i
  let S := posets (posets h)
  let R := orders (posets h)
  let ν := nextCutoff (limitPoset S cuts i) (limitOrder S R cuts i) (topThread i) γ
  stageRecord (stageAt S R cuts i γ ν) ν γ flag

private def scheduleBlueprint : OpenTuring.SetTheory.Recursion.RecursionBlueprint 1 where
  graph := “out h seed. ∃ i stages S R data previous values sup flag cuts γ P o z unit top ν A rowS rowR stage wf extra,
    !domain.dfn i h ∧ !posetsDef stages h ∧ !posetsDef S stages ∧ !ordersDef R stages ∧ !ordersDef data h ∧
    !posetsDef previous data ∧ !range.dfn values previous ∧ !sUnion.dfn sup values ∧ !flagDef flag i sup ∧
    !cutSetDef cuts h i flag ∧ !widthDef γ seed previous i ∧ !limitPosetDef P S cuts i ∧ !limitOrderDef o S R cuts i ∧
    !isEmpty z ∧ !singleton.dfn unit z ∧ !prod.dfn top i unit ∧ !nextCutoffDef ν P o top γ ∧
    !rankLevyNameDef A P o top γ ν ∧ !successorPosetDef rowS P o A ∧ !successorOrderDef rowR P o A ∧
    !kpair.dfn stage rowS rowR ∧ !kpair.dfn wf γ flag ∧ !kpair.dfn extra ν wf ∧ !kpair.dfn out stage extra”

private noncomputable def scheduleConstruction : OpenTuring.SetTheory.Recursion.Construction V scheduleBlueprint where
  map v h := scheduleStep (v 0) h
  map_defined := by
    refine .mk fun e => ?_
    simp [scheduleBlueprint,scheduleStep,stageRecord,stageAt,topThread,priorCutoffs,domain.defined.iff,posets_defines.iff,
      orders_defines.iff,range.defined.iff,sUnion.defined.iff,flag_defines.iff,cutSet_defines.iff,width_defines.iff,
      limitPoset_defines.iff,limitOrder_defines.iff,empty_spec.iff,singleton.defined.iff,prod.defined.iff,nextCutoff_defines.iff,
      rankLevyName_defines.iff,successorPoset_defines.iff,successorOrder_defines.iff,kpair.defined.iff,Matrix.comp_vecCons',
      Function.comp_def,Matrix.vec_single_eq_const]

/-- The canonical value of the schedule at one ordinal. -/
noncomputable def scheduleRow (seed i : V) : V := (scheduleConstruction (V := V)).result ![seed] i

def scheduleRowDef : SetTheorySemisentence 3 := scheduleBlueprint.result_dfn

theorem scheduleRow_defines : Defined (fun v : Fin 3 → V => v 0 = scheduleRow (v 2) (v 1)) scheduleRowDef := by
  refine .mk fun v => ?_
  have slots : (fun i : Fin 1 => v i.succ.succ) = ![v 2] := by
    funext i
    exact Fin.cases rfl (fun k => k.elim0) i
  have eq := (scheduleConstruction (V := V)).result_defined_iff v
  rw [slots] at eq
  exact eq

theorem scheduleRow_of_history {seed w : V} (seq : Seq w)
    (rows : ∀ i ∈ domain w, value w i = scheduleStep seed (w ↾ i)) {i : V} (hi : i ∈ domain w) :
    value w i = scheduleRow seed i := by
  letI := seq.1
  have typed := IsFunction.mem_function w
  have attempt : IsAttempt ((scheduleConstruction (V := V)).map ![seed]) w := by
    refine ⟨seq,fun k hk y => ?_⟩
    have dom : k ∈ domain w := seq.domain_eq.symm ▸ hk
    change (⟨k,y⟩ₖ : V) ∈ w ↔ y = scheduleStep seed (w ↾ k)
    rw [← rows k dom]
    exact ⟨fun hit => (value_of_entry hit).symm,fun eq => eq.symm ▸ function_value_entry typed dom⟩
  exact (scheduleConstruction (V := V)).result_eq_of_mem ![seed] i attempt (function_value_entry typed hi)

/-- This is the partial Woodin schedule defined by its least-cutoff
rule. A zero cutoff records absence of a witness; totality below the
desired height requires proving that every step has a witness. -/
theorem woodin_schedule (seed : V) (height : Ordinal V) :
    ∃ h : V, Seq h ∧ domain h = height.val ∧ ∀ i ∈ height.val, value h i = scheduleStep seed (h ↾ i) :=
  blueprint_history (scheduleConstruction (V := V)) ![seed] height

theorem scheduleRow_record (seed : V) (i : Ordinal V) :
    ∃ P o ν γ flag : V, scheduleRow seed i.val = stageRecord (⟨P,o⟩ₖ : V) ν γ flag := by
  obtain ⟨w,seq,dom,law⟩ := woodin_schedule seed i.succ
  have row := scheduleRow_of_history seq (fun t ht => law t (dom ▸ ht)) ((congrArg (fun t : V => i.val ∈ t) dom).mpr i.lt_succ)
  exact ⟨_,_,_,_,_,row.symm.trans (law i.val i.lt_succ)⟩

end OpenTuring.SetTheory.Forcing.Iteration
