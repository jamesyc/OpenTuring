module
public import OpenTuring.SetTheory.Classes.Coded.DescribedStage
public import OpenTuring.SetTheory.Recursion.FoundationFunctionHistory

/-! Coded covers propagated by actual ordinal recursion.  Formula-word
codes and the fixed covering carrier are independent parameters. -/
@[expose] public section

namespace OpenTuring.SetTheory.RelativeHierarchy

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open FFL.FirstOrder.SetTheory.Replacement
open OpenTuring.SetTheory.Classes OpenTuring.SetTheory.Graphs
open OpenTuring.SetTheory.Choice OpenTuring.SetTheory.Coding.FormulaWords
open OpenTuring.SetTheory.Recursion

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def describedCoverNext (data initial prior : V) : V := by
  classical
  exact if lh prior = ∅ then initial else
    if lh prior = SetTheory.succ (⋃ˢ lh prior) then
      describedSuccessor data (znth prior (⋃ˢ lh prior))
    else ⟨indexedUnion (lh prior) prior,
      unionCoverCode (kpair.π₁ data) (lh prior) prior⟩ₖ

theorem describedCoverNext_defined (data initial : V) :
    ℒₛₑₜ-function₁[V] (describedCoverNext data initial) := by
  let successor := (describedSuccessor_defines (V := V)).to_definable
  let union := (indexedUnion_defines (V := V)).to_definable
  let cover := (unionCoverCode_defines (V := V)).to_definable
  let R (out prior : V) :=
    (lh prior = ∅ ∧ out = initial) ∨
    (lh prior ≠ ∅ ∧ lh prior = SetTheory.succ (⋃ˢ lh prior) ∧
      out = describedSuccessor data (znth prior (⋃ˢ lh prior))) ∨
    (lh prior ≠ ∅ ∧ lh prior ≠ SetTheory.succ (⋃ˢ lh prior) ∧
      out = (⟨indexedUnion (lh prior) prior,
        unionCoverCode (kpair.π₁ data) (lh prior) prior⟩ₖ : V))
  have graph : ℒₛₑₜ-relation[V] R := by unfold R; definability
  exact graph.of_iff fun v => by
    symm
    change R (v 0) (v 1) ↔ v 0 = describedCoverNext data initial (v 1)
    unfold R
    rw [describedCoverNext]
    by_cases zero : lh (v 1) = ∅
    · rw [ite_eq_left zero]
      constructor
      · rintro (⟨_, out⟩ | ⟨ne, _⟩ | ⟨ne, _⟩)
        · exact out
        · exact (ne zero).elim
        · exact (ne zero).elim
      · exact fun out => .inl ⟨zero, out⟩
    · rw [ite_eq_right zero]
      by_cases next : lh (v 1) = SetTheory.succ (⋃ˢ lh (v 1))
      · rw [ite_eq_left next]
        constructor
        · rintro (⟨eq, _⟩ | ⟨_, _, out⟩ | ⟨_, ne, _⟩)
          · exact (zero eq).elim
          · exact out
          · exact (ne next).elim
        · exact fun out => .inr (.inl ⟨zero, next, out⟩)
      · rw [ite_eq_right next]
        constructor
        · rintro (⟨eq, _⟩ | ⟨_, eq, _⟩ | ⟨_, _, out⟩)
          · exact (zero eq).elim
          · exact (next eq).elim
          · exact out
        · exact fun out => .inr (.inr ⟨zero, next, out⟩)

noncomputable def describedCoverAt (data initial index : V) : V :=
  transfiniteRec (describedCoverNext data initial)
    (describedCoverNext_defined data initial) index

theorem describedCoverAt_defined (data initial : V) :
    ℒₛₑₜ-function₁[V] (describedCoverAt data initial) :=
  transfiniteRec_definable (describedCoverNext_defined data initial)

theorem describedCoverAt_history (data initial : V) (α : Ordinal V) :
    ∃ prior, Seq prior ∧ lh prior = (α : V) ∧
      (∀ β ∈ (α : V), znth prior β = describedCoverAt data initial β) ∧
      describedCoverAt data initial (α : V) = describedCoverNext data initial prior :=
  transfiniteRec_history _ (describedCoverNext_defined data initial) α

theorem describedCoverAt_spec {C words pairs ct wc cw initial : V}
    (populated : IsNonempty C) (pairGraph : pairs ∈ (C ×ˢ C) ^ C)
    (pairOnto : range pairs = C ×ˢ C)
    (cTuples : CoverCode C (tupleUniverse C) ct)
    (cWords : CoverCode C words wc) (cOmega : CoverCode C (ω : V) cw)
    (baseCover : CoverCode C (kpair.π₁ initial) (kpair.π₂ initial))
    (describes : ∀ S, ∀ y ∈ definableSubsets S, ∃ w ∈ words, IsFormulaWord w ∧
      ∃ i ∈ lh w, ∃ args ∈ tupleUniverse S,
        nodeArity w i = SetTheory.succ (lh args) ∧
        ∀ a ∈ S, a ∈ y ↔ Satisfies S w i (args ⁀' a))
    (α : Ordinal V) :
    let state := describedCoverAt (⟨C, words, pairs, ct, wc, cw⟩ₖ : V) initial (α : V)
    CoverCode C (kpair.π₁ state) (kpair.π₂ state) := by
  let data : V := ⟨C, words, pairs, ct, wc, cw⟩ₖ
  let states := describedCoverAt data initial
  let P (i : V) := CoverCode C (kpair.π₁ (states i)) (kpair.π₂ (states i))
  have defined : ℒₛₑₜ-predicate[V] P := by
    let atDef := describedCoverAt_defined data initial
    let coverDef := (coverCode_definable (V := V))
    unfold P states
    definability
  have each : ∀ i : Ordinal V, P (i : V) := by
    apply transfinite_induction P defined
    intro i earlier
    obtain ⟨prior, sequence, length, reads, computes⟩ := describedCoverAt_history data initial i
    change CoverCode C (kpair.π₁ (describedCoverAt data initial (i : V)))
      (kpair.π₂ (describedCoverAt data initial (i : V)))
    rw [computes]
    by_cases zero : (i : V) = ∅
    · simpa only [describedCoverNext, length, zero, ite_true] using baseCover
    by_cases next : (i : V) = SetTheory.succ (⋃ˢ (i : V))
    · let j := ⋃ˢ (i : V)
      have jIn : j ∈ (i : V) := next.symm ▸ mem_succ_self j
      have known := earlier (i.ordinal.of_mem jIn).toOrdinal jIn
      let previous := describedCoverAt data initial j
      have pCover : CoverCode C (kpair.π₁ previous) (kpair.π₂ previous) := known
      have result := describedSuccessor_spec populated pairGraph pairOnto cTuples cWords cOmega
        pCover (describes (kpair.π₁ previous))
      rw [describedCoverNext, length, ite_eq_right zero, ite_eq_left next,
        reads j jIn]
      simpa only [describedSuccessor, kpair.π₁_kpair, kpair.π₂_kpair, previous, data] using
        result.2
    · have well (j : V) (hj : j ∈ (i : V)) :
          IsOrdinal (indexedLength prior j) ∧
          indexedGraph prior j ∈ (indexedSet prior j) ^ (C ×ˢ indexedLength prior j) ∧
          range (indexedGraph prior j) = indexedSet prior j := by
        letI := sequence.IsFunction
        have valueRead : value prior j = describedCoverAt data initial j :=
          (value_of_entry (sequence.znth (length.symm ▸ hj))).trans (reads j hj)
        have known : P j := earlier (i.ordinal.of_mem hj).toOrdinal hj
        simpa only [indexedLength, indexedGraph, indexedSet, valueRead, P, states, CoverCode] using known
      rw [describedCoverNext, length, ite_eq_right zero, ite_eq_right next]
      simpa only [data, kpair.π₁_kpair, kpair.π₂_kpair] using unionCoverCode_spec i well
  exact each α

end OpenTuring.SetTheory.RelativeHierarchy
