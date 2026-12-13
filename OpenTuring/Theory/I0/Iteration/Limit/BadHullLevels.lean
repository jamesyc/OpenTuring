module
public import OpenTuring.Theory.I0.Iteration.Limit.FiniteTails

public section

open OpenTuring.SetTheory.Classes (relativeConstructibleStage)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (TransitiveClass)
open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint class_zf)

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.RelativeHierarchy

open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevelDef cumulativeLevel_defines)
open OpenTuring.OmegaInterpretation (add_zero add_mem_omega)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- This presentation of badness in a fixed hull depends internally only
on its support, its index, the carrier, and the current proper seed. -/
@[expose] def HullBad (C seed a s x : V) : Prop :=
  InnerBadPoint C seed (⟨⟨a,s⟩ₖ,⟨(0 : V),x⟩ₖ⟩ₖ : V)

def hullBadDef : SetTheorySemisentence 5 :=
  “C seed a s x. ∃ z l r code, !isEmpty z ∧ !kpair.dfn l a s ∧ !kpair.dfn r z x ∧ !kpair.dfn code l r ∧
    !innerBadPointDef C seed code”

theorem hullBad_defines : Defined (fun v : Fin 5 → V => HullBad (v 0) (v 1) (v 2) (v 3) (v 4)) hullBadDef := by
  have empty : Defined (fun v : Fin 1 → V => v 0 = ∅) isEmpty :=
    .mk fun v => by simpa [isEmpty, SetTheory.IsEmpty] using (isEmpty_iff_eq_empty (x := v 0))
  exact .mk fun v => by simp [hullBadDef,HullBad,empty.iff,kpair.defined.iff,innerBadPoint_defines.iff,
    zero_def,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

@[expose] def BadHullLevel (C seed supports a : V) : Prop :=
  ∃ index p, (⟨index,p⟩ₖ : V) ∈ supports ∧ ∃ x ∈ cumulativeLevel a,
    x ∈ definableHull (insert p (insert C C)) (relativeConstructibleStage C index) ∧ HullBad C seed index p x

def badHullLevelDef : SetTheorySemisentence 4 :=
  “C seed supports a. ∃ level, !cumulativeLevelDef level a ∧ ∃ i p key, !kpair.dfn key i p ∧ key ∈ supports ∧
    ∃ base D S H, !insert.dfn base C C ∧ !insert.dfn D p base ∧ !OpenTuring.SetTheory.Classes.relativeConstructibleStageDef S C i ∧
    !definableHullDef H D S ∧ ∃ x ∈ level, x ∈ H ∧ !hullBadDef C seed i p x”

theorem badHullLevel_defines : ℒₛₑₜ-relation₄[V] BadHullLevel via badHullLevelDef :=
  .mk fun v => by simp [badHullLevelDef,BadHullLevel,cumulativeLevel_defines.iff,kpair.defined.iff,insert.defined.iff,
    OpenTuring.SetTheory.Classes.relativeConstructibleStage_defines.iff,definableHull_defines.iff,hullBad_defines.iff,
    Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

@[expose] def LeastBadHullLevel (C seed supports a : V) : Prop :=
  IsOrdinal a ∧ BadHullLevel C seed supports a ∧ ∀ b ∈ a, ¬BadHullLevel C seed supports b

def leastBadHullLevelDef : SetTheorySemisentence 4 :=
  “C seed supports a. !IsOrdinal.dfn a ∧ !badHullLevelDef C seed supports a ∧
    ∀ b ∈ a, ¬!badHullLevelDef C seed supports b”

theorem leastBadHullLevel_defines : ℒₛₑₜ-relation₄[V] LeastBadHullLevel via leastBadHullLevelDef :=
  .mk fun v => by simp [leastBadHullLevelDef,LeastBadHullLevel,IsOrdinal.defined.iff,badHullLevel_defines.iff,
    Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

theorem least_bad_hull_level_moves {C seed supports a : V} {j : V → V}
    (elementary : OpenTuring.FirstOrder.MembershipFragment.Elementary (fun u v => u ∈ v) j)
    (carrier : j C = C) (params : j supports = supports) (least : LeastBadHullLevel C seed supports a) :
    LeastBadHullLevel C (j seed) supports (j a) := by
  have moved := (SetTheoryMap.relation elementary leastBadHullLevel_defines ![C,seed,supports,a]).mp least
  change LeastBadHullLevel (j C) (j seed) (j supports) (j a) at moved
  rwa [carrier,params] at moved

theorem Witness.hull_bad_at_time {height κ W X U graph history square n crit : V}
    (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal)
    (clock : CarrierRangeClock X) (pairs : square ∈ (X ×ˢ X) ^ X) (onto : range square = X ×ˢ X)
    (each : ∀ i ∈ (ω : V), IterationState height W X (znth history i) ∧ Advances X (znth history i) (znth history (SetTheory.succ i)))
    (hn : n ∈ (ω : V)) (j : Witness height crit W X (kpair.π₁ (znth history n)) (kpair.π₂ (znth history n)))
    (a s x : ConstructiblePoint X) :
    letI := class_zf X
    let C := basePoint X
    IsOrdinal a → OrdinalSupport s → FixedByIteration X history a.val → FixedByIteration X history s.val →
    x ∈ definableHull (insert s (insert C C)) (relativeConstructibleStage C a) →
    (HullBad C (⟨_,j.proper⟩ : ConstructiblePoint X) a s x ↔ BadAt X history (⟨n,x.val⟩ₖ : V)) := by
  letI := class_zf X
  let Point := ConstructiblePoint X
  let C := basePoint X
  let seed : Point := ⟨_,j.proper⟩
  let code : Point := ⟨⟨a,s⟩ₖ,⟨(0 : Point),x⟩ₖ⟩ₖ
  let tail := finiteTail history n
  dsimp only
  intro ordinal support fa fs hx
  let jClosed : OpenTuring.SetTheory.Rank.SuccClosed j.heightOrdinal.toOrdinal :=
    (show w.heightOrdinal.toOrdinal = j.heightOrdinal.toOrdinal from Ordinal.ext rfl) ▸ closed
  have steps := finiteTail_steps hn each
  have first : znth tail 0 = (⟨kpair.π₁ (znth history n),kpair.π₂ (znth history n)⟩ₖ : V) := by
    rw [finiteTail_at _ _ zero_mem_ω, OpenTuring.OmegaInterpretation.add_zero]
    exact (each n hn).1.1
  have stays {v : V} (h : FixedByIteration X history v) : FixedByIteration X tail v := by
    intro i hi
    rw [finiteTail_at _ _ hi]
    exact h _ (add_mem_omega _ _ hn hi)
  obtain ⟨p,root,unique⟩ := j.ambient_limit_map_at jClosed clock pairs onto (fun i hi => (steps i hi).1) zero_mem_ω x.property
  have zero : (0 : Point).val = (0 : V) := TransitiveClass.ofNat_val 0
  obtain ⟨trace,read,alive⟩ := j.trace_at_fixed_hull jClosed clock pairs onto first steps a s 0 x ordinal support
    (stays fa) (stays fs) zero_mem_ω hx (by simpa only [zero] using root)
  have corresponds := (traceCorresponds_iff seed code p).mpr ⟨trace,read,alive⟩
  have interpretation := j.inner_bad_point_iff jClosed clock pairs onto first steps code corresponds
  have inTail : AmbientBadPoint X tail p ↔ BadAt X tail (⟨(0 : V),x.val⟩ₖ : V) :=
    ⟨fun bad => ⟨p,root,bad⟩,fun ⟨q,atQ,bad⟩ => unique q atQ ▸ bad⟩
  exact interpretation.trans (inTail.trans (w.bad_at_finite_tail closed clock pairs onto (fun i hi => (each i hi).1) hn x.property))

end OpenTuring.Theory.I0.Iteration
