module
public import OpenTuring.SetTheory.Classes.TransitiveClassStages
public import OpenTuring.Theory.I0.Iteration.Ultrapower.ClassMap
public import OpenTuring.Theory.I0.Iteration.Limit.LimitStability

public section

open OpenTuring.SetTheory.Classes (RelativeConstructible class_mem definableSubsets mem_definableSubsets mem_stage_limit relativeConstructibleStage relativeConstructibleStage_defines stage_successor stage_zero_of_transitive)

open OpenTuring.SetTheory.Recursion

open OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (TransitiveClass)
open OpenTuring.SetTheory.Classes (ConstructiblePoint class_zf)

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.RelativeHierarchy

open OpenTuring.SetTheory.Coding.FormulaWords (Satisfies satisfies_defines mem_tupleUniverse)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private def subsetReadDef : SetTheorySemisentence 5 :=
  “x D w i args. ∀ z, z ∈ x ↔ z ∈ D ∧ ∃ v, !seqCons.dfn v args z ∧ !OpenTuring.SetTheory.Coding.FormulaWords.satisfiesDef D w i v”

private theorem subsetRead_eval (x D w i args : V) : subsetReadDef.Evalb ![x,D,w,i,args] ↔
    ∀ z, z ∈ x ↔ z ∈ D ∧ Satisfies D w i (args ⁀' z) := by
  simp [subsetReadDef,seqCons.defined.iff,satisfies_defines.iff,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

private theorem stable_image_iff {height κ W X U graph p : V} (j : Witness height κ W X U graph)
    (hp : RelativeConstructible X p) :
    MapAt X U p p ↔ j.classMap (⟨p,hp⟩ : ConstructiblePoint X) = ⟨p,hp⟩ := by
  let x : ConstructiblePoint X := ⟨p,hp⟩
  change MapAt X U x.val x.val ↔ j.classMap x = x
  constructor
  · intro h
    exact Subtype.ext (j.classMap_value x x.val h)
  · intro e
    exact (congrArg (fun z : ConstructiblePoint X => MapAt X U x.val z.val) e).mp (j.classMap_at x)

section Iteration
variable {height κ W X U graph history square : V}
variable (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal)
variable (clock : CarrierRangeClock X) (pairs : square ∈ (X ×ˢ X) ^ X) (onto : range square = X ×ˢ X)
variable (start : znth history 0 = (⟨U,graph⟩ₖ : V))
variable (each : ∀ i ∈ (ω : V), IterationState height W X (znth history i) ∧ Advances X (znth history i) (znth history (SetTheory.succ i)))

/-- The entries of a defining assignment need only be eventually fixed.
Their internal finite length supplies a common cutoff. -/
theorem stable_definable_subset (D : ConstructiblePoint X) (s : V)
    (states : ∀ i ∈ (ω : V), IterationState height W X (znth history i))
    (stableD : EventuallyFixed X history D.val)
    (members : ∀ z ∈ D.val, EventuallyFixed X history z)
    (inside : s ∈ definableSubsets D.val) : EventuallyFixed X history s := by
  letI := class_zf X
  let Point := ConstructiblePoint X
  have sh : s ∈ (definableSubsets D).val := (definableSubsets_val D).symm ▸ inside
  let x : Point := ⟨s,class_mem (definableSubsets D).property sh⟩
  obtain ⟨sub,description⟩ := (mem_definableSubsets s D.val).mp inside
  obtain ⟨word,numeric,formed,i,hi,params,hp,_,reads⟩ := class_numeric_definition (d := D) description
  obtain ⟨seq,len,rangeSub⟩ := (mem_tupleUniverse D params).mp hp
  have paramStable : EventuallyFixed X history params.val := by
    apply tuple_eventually_fixed states params seq len
    intro z hz
    exact members _ (rangeSub _ (mem_range_of_kpair_mem (seq.znth hz)))
  have spec : subsetReadDef.Evalb ![x,D,word,i,params] := by
    apply (subsetRead_eval x D word i params).mpr
    intro z
    exact ⟨fun h => ⟨sub _ h,(reads z (sub _ h)).mp h⟩, fun h => (reads z h.1).mpr h.2⟩
  have iNat : i ∈ (ω : Point) := (show IsTransitive (ω : Point) from inferInstance).transitive _ formed.2.1 i hi
  apply (stableD.and paramStable).mono
  intro n hn fixed
  let j := (states n hn).2.choose_spec
  have wordFixed := fixes_numeric_word j.classMap_elementary j.classMap_fixes_naturals word ((class_formula_word_iff word).mp formed) numeric
  have moved := (SetTheoryMap.preserves j.classMap_elementary subsetReadDef ![x,D,word,i,params]).mp spec
  have env : j.classMap ∘ (![x,D,word,i,params] : Fin 5 → Point) = ![j.classMap x,D,word,i,params] := by
    funext r
    fin_cases r
    · rfl
    · exact (stable_image_iff j D.property).mp fixed.1
    · exact wordFixed
    · exact j.classMap_fixes_naturals _ iNat
    · exact (stable_image_iff j params.property).mp fixed.2
  rw [env] at moved
  have same : j.classMap x = x := mem_ext_iff.mpr fun z =>
    ((subsetRead_eval _ _ _ _ _).mp moved z).trans ((subsetRead_eval _ _ _ _ _).mp spec z).symm
  exact (stable_image_iff j x.property).mpr same

include w closed clock pairs onto start each

/-- Relative constructibility preserves eventual stability when the
transitive base and all its elements are eventually fixed. -/
theorem Witness.stable_relative_hierarchy (B : ConstructiblePoint X) (tr : IsTransitive B.val)
    (stableB : EventuallyFixed X history B.val) (base : ∀ z ∈ B.val, EventuallyFixed X history z)
    {z : V} (hz : RelativeConstructible B.val z) : EventuallyFixed X history z := by
  letI := class_zf X
  let Point := ConstructiblePoint X
  let P (a : V) := ∀ y ∈ relativeConstructibleStage B.val a, EventuallyFixed X history y
  have defined : ℒₛₑₜ-predicate[V] P := by
    letI := (relativeConstructibleStage_defines (V := V)).to_definable
    letI := (eventuallyFixed_defines (V := V)).to_definable
    unfold P
    definability
  have all : ∀ a : Ordinal V, P a.val := by
    apply transfinite_induction P defined
    intro a earlier
    by_cases zero : a.val = ∅
    · intro y member
      change y ∈ relativeConstructibleStage B.val a.val at member
      rw [zero,stage_zero_of_transitive tr] at member
      rcases mem_insert.mp member with rfl | h
      · exact stableB
      · exact base y h
    by_cases successor : a.val = SetTheory.succ (⋃ˢ a.val)
    · let b := (IsOrdinal.sUnion (fun i hi => a.ordinal.of_mem hi)).toOrdinal
      have same : a = b.succ := Ordinal.ext successor
      have lt : b < a := same.symm ▸ b.lt_succ
      let idx : Point := ⟨b,OpenTuring.SetTheory.Classes.ordinal_in_class X b⟩
      let D := relativeConstructibleStage B idx
      have evalD : D.val = relativeConstructibleStage B.val b.val :=
        TransitiveClass.stage_val_at_ambient_ordinal B tr (OpenTuring.SetTheory.Classes.ordinal_in_class X) b
      have idxStable : EventuallyFixed X history b.val := by
        obtain ⟨t,ht,after⟩ := w.iteration_ordinals_eventually_fixed closed clock pairs onto start each b
        exact ⟨SetTheory.succ t,ω_succ_closed ht,fun k hk later => after k hk (later _ (mem_succ_self t))⟩
      have stableD : EventuallyFixed X history D.val := by
        apply (stableB.and idxStable).mono
        intro k hk h
        let j := (each k hk).1.2.choose_spec
        exact (stable_image_iff j D.property).mpr (fixes_constructible_stage j.classMap_elementary
          ((stable_image_iff j B.property).mp h.1) ((stable_image_iff j idx.property).mp h.2))
      intro y member
      have hit : y ∈ definableSubsets D.val := by
        rw [evalD,← stage_successor,← same]
        exact member
      exact stable_definable_subset D y (fun k hk => (each k hk).1) stableD (fun u hu => earlier b lt u (evalD ▸ hu)) hit
    · intro y member
      obtain ⟨b,hb,inside⟩ := (mem_stage_limit B.val a zero successor y).mp member
      exact earlier (a.ordinal.of_mem hb).toOrdinal hb y inside
  obtain ⟨a,ord,hit⟩ := hz
  exact all ord.toOrdinal z hit

end Iteration
end OpenTuring.Theory.I0.Iteration
