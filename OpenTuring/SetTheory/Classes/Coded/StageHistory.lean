module
public import OpenTuring.SetTheory.Classes.Coded.SatisfactionAbsoluteness
public import OpenTuring.SetTheory.Choice.CodedOrdinalCover
public import OpenTuring.SetTheory.Recursion.FoundationFunctionHistory

/-! Identify the first component of a coded hierarchy history.  The
verification uses the ambient model's own ordinal induction, with the
history as a set parameter. -/
@[expose] public section

namespace OpenTuring.SetTheory.RelativeHierarchy

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Classes OpenTuring.SetTheory.Graphs
open OpenTuring.SetTheory.Coding.FormulaWords

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {X : V} [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "Point" => ConstructiblePoint X

/-- Operational laws for a state update whose first component is a
constructible stage.  Other components may carry arbitrary additional
verified data. -/
structure StageUpdate (F : Point → Point) : Prop where
  zero : ∀ prior, lh prior = ∅ →
    (kpair.π₁ (F prior)).val = relativeConstructibleStage X (∅ : V)
  successor : ∀ prior, lh prior ≠ ∅ →
    lh prior = SetTheory.succ (⋃ˢ lh prior) →
    kpair.π₁ (F prior) = definableSubsets (kpair.π₁ (znth prior (⋃ˢ lh prior)))
  limit : ∀ prior, lh prior ≠ ∅ →
    lh prior ≠ SetTheory.succ (⋃ˢ lh prior) →
    kpair.π₁ (F prior) = indexedUnion (lh prior) prior

private theorem prior_reads {f i j : Point} (seq : Seq f)
    (within : i ∈ lh f) (earlier : j ∈ i) :
    znth (f ↾ i) j = znth f j ∧ value (f ↾ i) j = znth f j := by
  letI : IsOrdinal i := (isOrdinal_lh f).of_mem within
  have bound : i ⊆ lh f := (isOrdinal_lh f).toIsTransitive.transitive i within
  have edge : (⟨j, znth f j⟩ₖ : Point) ∈ f ↾ i :=
    kpair_mem_restrict_iff.mpr ⟨seq.znth (bound j earlier), earlier⟩
  letI : IsFunction (f ↾ i) := (seq.restrict bound).IsFunction
  exact ⟨(seq.restrict bound).znth_eq_of_mem edge, value_of_entry edge⟩

theorem StageUpdate.ambient_history {F : Point → Point}
    (update : StageUpdate F) {f : Point} (records : IsAttempt F f) :
    ∀ i ∈ lh f.val,
      kpair.π₁ (znth f.val i) = relativeConstructibleStage X i := by
  let P (i : V) := i ∈ lh f.val →
    kpair.π₁ (znth f.val i) = relativeConstructibleStage X i
  have defined : ℒₛₑₜ-predicate[V] P := by
    let levels := (relativeConstructibleStage_defines (V := V)).to_definable
    unfold P
    definability
  have each : ∀ i : Ordinal V, P (i : V) := by
    apply transfinite_induction P defined
    intro i earlier hi
    have member : (i : V) ∈ (lh f).val := (class_lh_val f).symm ▸ hi
    let p : Point := ⟨i, class_mem (lh f).property member⟩
    have hp : p ∈ lh f := member
    letI : IsOrdinal p := (TransitiveClass.ordinal_iff p).mpr i.ordinal
    let prior := f ↾ p
    have sub : p ⊆ lh f := (isOrdinal_lh f).toIsTransitive.transitive _ hp
    have len : lh prior = p := records.1.lh_restrict sub
    have read : znth f p = F prior := (records.2 _ hp _).mp (records.1.znth hp)
    have nth : (znth f p).val = znth f.val (i : V) := class_nth_val records.1 hp
    change kpair.π₁ (znth f.val (i : V)) = relativeConstructibleStage X (i : V)
    rw [← nth, ← class_pi1_val, read]
    by_cases zero : p = ∅
    · have index : (i : V) = ∅ :=
        (congrArg Subtype.val zero).trans TransitiveClass.empty_val
      rw [index]
      exact update.zero prior (len.trans zero)
    by_cases next : p = SetTheory.succ (⋃ˢ p)
    · let j := ⋃ˢ p
      have jIn : j ∈ p := next.symm ▸ mem_succ_self j
      have jPast : j ∈ lh f := sub j jIn
      have jInV : j.val ∈ (i : V) := jIn
      let β := (IsOrdinal.of_mem jInV).toOrdinal
      have correct := earlier β jInV
        (class_lh_val f ▸ (show j.val ∈ (lh f).val from jPast))
      let previous := kpair.π₁ (znth f j)
      have priorVal : previous.val = relativeConstructibleStage X (β : V) :=
        (class_pi1_val (znth f j)).trans
          ((congrArg kpair.π₁ (class_nth_val records.1 jPast)).trans correct)
      have level : (i : V) = SetTheory.succ (β : V) :=
        (congrArg Subtype.val next).trans (TransitiveClass.succ_val j)
      have stage : relativeConstructibleStage X (i : V) =
          definableSubsets (relativeConstructibleStage X (β : V)) :=
        (congrArg (relativeConstructibleStage X) level).trans (stage_successor X β)
      rw [update.successor prior (len ▸ zero) (by simpa only [len] using next), len,
        (prior_reads records.1 hp jIn).1]
      change (definableSubsets previous).val = relativeConstructibleStage X (i : V)
      rw [definableSubsets_val, priorVal, stage]
    · have nonzero : (i : V) ≠ ∅ :=
        fun e => zero (Subtype.ext (e.trans TransitiveClass.empty_val.symm))
      have limit : (i : V) ≠ SetTheory.succ (⋃ˢ (i : V)) := fun e =>
        next (Subtype.ext (by rw [TransitiveClass.succ_val, class_sUnion_val]; exact e))
      have previous (j : Point) (h : j ∈ p) :
          (indexedSet prior j).val = relativeConstructibleStage X j.val := by
        have jIn : j ∈ lh f := sub j h
        have jInV : j.val ∈ (i : V) := h
        have correct := earlier (IsOrdinal.of_mem jInV).toOrdinal jInV
          (class_lh_val f ▸ (show j.val ∈ (lh f).val from jIn))
        have atJ : value prior j = znth f j := (prior_reads records.1 hp h).2
        rw [indexedSet, atJ, class_pi1_val, class_nth_val records.1 jIn]
        exact correct
      rw [update.limit prior (len ▸ zero) (by simpa only [len] using next), len]
      apply mem_ext_iff.mpr
      intro x
      rw [mem_stage_limit X i nonzero limit]
      constructor
      · intro found
        let y : Point := ⟨x, class_mem (indexedUnion p prior).property found⟩
        obtain ⟨j, hj, applies⟩ :=
          mem_indexedUnion.mp (show y ∈ indexedUnion p prior from found)
        exact ⟨j.val, hj, previous j hj ▸ applies⟩
      · rintro ⟨j, hj, applies⟩
        let q : Point := ⟨j, class_mem p.property hj⟩
        have found : x ∈ (indexedSet prior q).val := (previous q hj).symm ▸ applies
        let y : Point := ⟨x, class_mem (indexedSet prior q).property found⟩
        exact (mem_indexedUnion.mpr ⟨q, hj, found⟩ : y ∈ indexedUnion p prior)
  intro i hi
  exact each ((isOrdinal_lh f.val).of_mem hi).toOrdinal hi

end OpenTuring.SetTheory.RelativeHierarchy
