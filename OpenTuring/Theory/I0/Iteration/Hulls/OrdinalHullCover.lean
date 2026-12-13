module
public import OpenTuring.Theory.I0.Iteration.Hulls.FixedChartAddresses
public import OpenTuring.Theory.I0.Iteration.Hulls.FixedHullCoverage

public section

open OpenTuring.SetTheory.Classes (relativeConstructibleStage)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint class_zf TransitiveClass)

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.AssignmentCode (Domain)

open OpenTuring.OmegaInterpretation (mem_ofNat_iff)
open OpenTuring.FirstOrder.MembershipFragment (lower lower_eval)
open OpenTuring.SetTheory.RelativeHierarchy

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private def ordinalSupportReadDef : SetTheorySemisentence 8 :=
  “y C support c w i code n. ∃ zero one two stage a slot p,
    !isEmpty zero ∧ !succ.dfn one zero ∧ !succ.dfn two one ∧
    !znth.dfn stage support zero ∧ !znth.dfn a support one ∧ !znth.dfn slot support two ∧
    !canonicalStageReadDef C a c slot p ∧ !fixedHullReadDef C stage p w i code n y”

private theorem ordinalSupportRead_eval (y C s c w i code n : V) : ordinalSupportReadDef.Evalb ![y,C,s,c,w,i,code,n] ↔
    ∃ p, CanonicalStageRead C (znth s 1) c (znth s 2) p ∧ FixedHullRead C (znth s 0) p w i code n y := by
  have empty : Defined (fun v : Fin 1 → V => v 0 = ∅) isEmpty :=
    .mk fun v => by simpa [isEmpty, SetTheory.IsEmpty] using (isEmpty_iff_eq_empty (x := v 0))
  have one : SetTheory.succ (∅ : V) = (1 : V) := rfl
  have two : SetTheory.succ (1 : V) = (2 : V) := rfl
  simp [ordinalSupportReadDef, empty.iff, succ.defined.iff, znth.defined.iff, canonicalStageRead_defines.iff,
    fixedHullRead_defines.iff, one, two, zero_def, Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

/-- The fixed hulls that cover the class can be chosen with an ordinal
support. This makes every other candidate support eventually stable. -/
theorem Witness.fixed_ordinal_hulls_cover {height κ W X U graph history square : V}
    (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal)
    (clock : CarrierRangeClock X) (pairs : square ∈ (X ×ˢ X) ^ X) (onto : range square = X ×ˢ X)
    (states : ∀ n ∈ (ω : V), IterationState height W X (znth history n)) (x : ConstructiblePoint X) :
    letI := class_zf X
    ∃ δ : Ordinal V, ∃ p : ConstructiblePoint X, CommonFixedOrdinal X history δ.val ∧
      Seq p ∧ lh p ∈ (ω : ConstructiblePoint X) ∧ (∀ i ∈ lh p, IsOrdinal (znth p i)) ∧ FixedByIteration X history p.val ∧
      x ∈ definableHull (insert p (insert (basePoint X) (basePoint X)))
        (relativeConstructibleStage (basePoint X) (⟨δ,OpenTuring.SetTheory.Classes.ordinal_in_class X δ⟩ : ConstructiblePoint X)) := by
  letI := class_zf X
  let Point := ConstructiblePoint X
  let C := basePoint X
  have inHull := w.fixed_hulls_cover closed clock pairs onto states x
  obtain ⟨index, p, word, slot, code, length, fa, fp, hw, hs, hc, hl, reads, unique⟩ :=
    w.fixed_hull_has_description closed x inHull
  obtain ⟨a, i, c, cIn, fixedA, fixedI, pReads⟩ := w.fixed_point_has_fixed_chart_address closed states p fp.2
  let indices : Fin 3 → Point := ![index,a,i]
  let support := vecToSeq indices
  have seq : Seq support := vecToSeq_seq indices
  have len : lh support = (3 : Point) := lh_vecToSeq indices
  have finite : lh support ∈ (ω : Point) := len.symm ▸ ofNat_mem_ω 3
  have entries (j : Fin 3) : znth support (j.val : Point) = indices j := seq.znth_eq_of_mem (mem_vectoSeq indices j)
  have fixedSlot (b : Point) (hb : b ∈ lh support) : CommonFixedOrdinal X history (znth support b).val := by
    obtain ⟨j, rfl⟩ := mem_ofNat_iff.mp (len ▸ hb)
    rw [entries j]
    fin_cases j
    · exact fa
    · exact fixedA
    · exact fixedI
  have allOrdinal (b : Point) (hb : b ∈ lh support) : IsOrdinal (znth support b) :=
    (TransitiveClass.ordinal_iff _).mpr (fixedSlot b hb).1
  let D := insert support (insert C C)
  let params : Fin 7 → Point := ![C,support,c,word,slot,code,length]
  have parameter (z : Point) (hz : z ∈ C) : z ∈ D := mem_insert.mpr (.inr (mem_insert.mpr (.inr hz)))
  have contained (j : Fin 7) : (params j).val ∈ D.val := by
    fin_cases j
    · exact (mem_insert.mpr (.inr (mem_insert.mpr (.inl rfl))) : C ∈ D)
    · exact (mem_insert.mpr (.inl rfl) : support ∈ D)
    · exact parameter c cIn
    · exact parameter word hw
    · exact parameter slot hs
    · exact parameter code hc
    · exact parameter length hl
  let actual (j : Fin 7) : Domain (fun a b : V => a ∈ b) D.val := ⟨(params j).val, contained j⟩
  let formula := lower ordinalSupportReadDef id Empty.elim
  have identifies (y : Point) : formula.eval ((· ∈ ·) : ConstructiblePoint X → ConstructiblePoint X → Prop) (Fin.cases y params) ↔ y = x := by
    have args : (Fin.cases y params : Fin 8 → Point) = ![y,C,support,c,word,slot,code,length] := by
      funext j
      fin_cases j <;> rfl
    have truth : formula.eval ((· ∈ ·) : ConstructiblePoint X → ConstructiblePoint X → Prop) (Fin.cases y params) ↔ ordinalSupportReadDef.Evalb ![y,C,support,c,word,slot,code,length] := by
      rw [args]
      change (lower ordinalSupportReadDef id Empty.elim).eval (fun a b : Point => a ∈ b) _ ↔ _
      simpa only [Function.comp_id, Empty.eq_elim, Semiformula.Evalb.eq_1] using
        lower_eval ordinalSupportReadDef id Empty.elim ![y,C,support,c,word,slot,code,length]
    have first : znth support 0 = index := entries (0 : Fin 3)
    have second : znth support 1 = a := entries (1 : Fin 3)
    have third : znth support 2 = i := entries (2 : Fin 3)
    rw [truth, ordinalSupportRead_eval, first, second, third]
    constructor
    · rintro ⟨q, atQ, found⟩
      have eq := w.canonical_stage_read_unique closed ((TransitiveClass.ordinal_iff a).mpr fixedA.1) atQ pReads
      exact unique y (eq ▸ found)
    · rintro rfl
      exact ⟨p, pReads, reads⟩
  obtain ⟨δ, fixed, member⟩ := w.fixed_stage_hull_of_formula closed clock pairs onto states formula support x actual
    (fun y => by simpa only [actual] using identifies y)
  exact ⟨δ,support,fixed,seq,finite,allOrdinal,fixed_ordinal_support states support seq finite fixedSlot,member⟩

end OpenTuring.Theory.I0.Iteration
