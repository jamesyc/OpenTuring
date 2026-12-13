module
public import OpenTuring.Theory.I0.Iteration.Limit.FirstLimitModel

public section


open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint class_zf)

namespace OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.RelativeHierarchy OpenTuring.SetTheory.Collapse
open OpenTuring.SetTheory.Coding.SetAssignments (at_defines at_iff_mem_kpair)
open OpenTuring.SetTheory.Graphs (atDef)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "E" => (fun a b : V => a ∈ b)

/-- Evaluate a code by membership recursion on a set of trace codes.
Several codes can have the same value. -/
@[expose] def TraceEvaluation (C seed W g : V) : Prop :=
  Attempt W (InnerHullCompare E C seed) g ∧ domain g = W

@[expose] def InnerLimitValue (C seed c x : V) : Prop :=
  ∃ B : V, c ∈ B ∧ ∀ W, B ⊆ W → ∃ g, TraceEvaluation C seed W g ∧ (⟨c,x⟩ₖ : V) ∈ g

private def traceMembership : SetTheorySemisentence 4 := innerHullCompareDef (“x y. x ∈ y”)

def traceEvaluationDef : SetTheorySemisentence 4 :=
  “C seed W g. !IsFunction.dfn g ∧ !domain.dfn W g ∧ ∀ a v, !atDef g a v →
    ∀ z, z ∈ v ↔ ∃ b ∈ W, !traceMembership C seed b a ∧ !atDef g b z”

theorem traceEvaluation_defines : ℒₛₑₜ-relation₄[V] TraceEvaluation via traceEvaluationDef := by
  have memDef : ℒₛₑₜ-relation[V] E via “x y. x ∈ y” := .mk fun v => by simp
  have relation : ℒₛₑₜ-relation₄[V] (InnerHullCompare E) via traceMembership := innerHullCompare_defines memDef
  refine .mk fun v => ?_
  simp [traceEvaluationDef,TraceEvaluation, IsFunction.defined.iff, domain.defined.iff,
    relation.iff,at_defines.iff,at_iff_mem_kpair,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]
  constructor
  · rintro ⟨fn,dom,eq⟩
    exact ⟨⟨fn,dom ▸ subset_refl _,fun _ _ _ h _ => dom ▸ h,eq⟩,dom.symm⟩
  · rintro ⟨h,dom⟩
    exact ⟨h.function,dom.symm,h.equation⟩

def innerLimitValueDef : SetTheorySemisentence 4 :=
  “C seed c x. ∃ B, c ∈ B ∧ ∀ W, !isSubsetOf B W → ∃ g, !traceEvaluationDef C seed W g ∧ !atDef g c x”

theorem innerLimitValue_defines : ℒₛₑₜ-relation₄[V] InnerLimitValue via innerLimitValueDef :=
  .mk fun v => by simp [innerLimitValueDef,InnerLimitValue,Subset.defined_isSubsetOf.iff,
    traceEvaluation_defines.iff,at_defines.iff,at_iff_mem_kpair,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

theorem innerLimitValue_unique {C seed c x y : V} (one : InnerLimitValue C seed c x)
    (two : InnerLimitValue C seed c y) (wf : ∀ W, InternallyWellFounded W (InnerHullCompare E C seed)) : x = y := by
  obtain ⟨A,_,left⟩ := one
  obtain ⟨B,_,right⟩ := two
  obtain ⟨f,hf,atX⟩ := left (A ∪ B) (fun a ha => mem_union_iff.mpr (.inl ha))
  obtain ⟨g,hg,atY⟩ := right (A ∪ B) (fun b hb => mem_union_iff.mpr (.inr hb))
  exact Attempt.agree (wf _) hf.1 hg.1 atX atY

theorem Witness.inner_trace_set_wellFounded {height κ W X U graph history square : V}
    (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal)
    (clock : CarrierRangeClock X) (pairs : square ∈ (X ×ˢ X) ^ X) (onto : range square = X ×ˢ X)
    (start : znth history 0 = (⟨U,graph⟩ₖ : V))
    (each : ∀ n ∈ (ω : V), IterationState height W X (znth history n) ∧ Advances X (znth history n) (znth history (SetTheory.succ n)))
    (A : ConstructiblePoint X) :
    letI := class_zf X
    InternallyWellFounded A (InnerHullCompare (fun a b => a ∈ b) (basePoint X) (⟨graph,w.proper⟩ : ConstructiblePoint X)) := by
  letI := class_zf X
  let Point := ConstructiblePoint X
  let seed : Point := ⟨graph,w.proper⟩
  intro B _ pop
  by_contra failed
  have serial (a : Point) (ha : a ∈ B) : ∃ b ∈ B, InnerHullCompare (fun u v => u ∈ v) (basePoint X) seed b a := by
    by_contra absent
    exact failed ⟨a,ha,fun b hb e => absent ⟨b,hb,e⟩⟩
  obtain ⟨a,ha⟩ := pop.nonempty
  obtain ⟨b,hb,edge⟩ := serial a ha
  obtain ⟨_,p,_,atA,_⟩ := (w.correspondence_membership closed clock pairs onto start each b a).mp edge
  have bad := (w.inner_bad_point_iff closed clock pairs onto start each a atA).mp ⟨B,ha,serial⟩
  obtain ⟨S,hp,nodes,desc⟩ := bad
  obtain ⟨q,hq,least⟩ := w.ambient_limit_wellFounded closed clock pairs onto each S nodes S (subset_refl S) ⟨p,hp⟩
  obtain ⟨r,hr,below⟩ := desc q hq
  exact least r hr below

end OpenTuring.Theory.I0.Iteration
