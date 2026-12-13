module
public import OpenTuring.SetTheory.Coding.TupleHistories
public import OpenTuring.SetTheory.Classes.Coded.StageEnumeration

public section


open OpenTuring.SetTheory.Coding.FormulaWords (tupleUniverse_eq_histories)

open OpenTuring.SetTheory.Classes (class_mem definableSubsets mem_definableSubsets mem_stage_limit relativeConstructibleStage relativeConstructibleStage_defines stage_in_class stage_successor)

open OpenTuring.SetTheory.Recursion

open OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint TransitiveClass)

namespace OpenTuring.SetTheory.RelativeHierarchy

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory

open OpenTuring.SetTheory.Rank (cumulativeLevel)
open OpenTuring.SetTheory.Coding.FormulaWords (tupleUniverse IsFormulaWord nodeArity Satisfies)
open OpenTuring.SetTheory.Graphs (indexedSet indexedLength indexedGraph indexedUnion indexedUnionDef indexedUnion_defines mem_indexedUnion unionCoverCode unionCoverCodeDef unionCoverCode_defines unionCoverCode_spec value_of_entry)
open OpenTuring.SetTheory.Choice (CoverCode coverCode_definable OrdinalCover)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private noncomputable def stageCoverNext (data initial prior : V) : V := by
  classical
  exact if lh prior = ∅ then initial else
    if lh prior = SetTheory.succ (⋃ˢ lh prior) then successorCoverState data (znth prior (⋃ˢ lh prior))
    else ⟨indexedUnion (lh prior) prior, unionCoverCode (kpair.π₁ data) (lh prior) prior⟩ₖ

private def stageCoverNextDef : SetTheorySemisentence 4 :=
  “out prior data initial. ∃ len last succ, !lh.dfn len prior ∧ !sUnion.dfn last len ∧ !succ.dfn succ last ∧
    ((!isEmpty len ∧ out = initial) ∨
      (¬!isEmpty len ∧ len = succ ∧ ∃ previous, !znth.dfn previous prior last ∧ !successorCoverStateDef out data previous) ∨
      (¬!isEmpty len ∧ len ≠ succ ∧ ∃ C stage cover, !kpair.π₁.dfn C data ∧ !indexedUnionDef stage len prior ∧
        !unionCoverCodeDef cover C len prior ∧ !kpair.dfn out stage cover))”

private theorem stageCoverNext_defines :
    DefinedFunction (fun v : Fin 3 → V => stageCoverNext (v 1) (v 2) (v 0)) stageCoverNextDef := by
  classical
  have empty : Defined (fun v : Fin 1 → V => v 0 = ∅) isEmpty :=
    .mk fun v => by simpa [isEmpty, SetTheory.IsEmpty] using (isEmpty_iff_eq_empty (x := v 0))
  refine .mk fun v => ?_
  change stageCoverNextDef.Evalb v ↔ v 0 = stageCoverNext (v 2) (v 3) (v 1)
  by_cases zero : lh (v 1) = ∅
  · rw [stageCoverNext, ite_eq_left zero]
    simp [stageCoverNextDef, zero, empty.iff, sUnion.defined.iff, succ.defined.iff, lh.defined.iff,
      Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]
  · rw [stageCoverNext, ite_eq_right zero]
    have inhabited := ne_empty_iff_isNonempty.mp zero
    by_cases next : lh (v 1) = SetTheory.succ (⋃ˢ lh (v 1))
    · rw [ite_eq_left next]
      simp [stageCoverNextDef, zero, inhabited, empty.iff, sUnion.defined.iff, succ.defined.iff,
        lh.defined.iff, znth.defined.iff, successorCoverState_defines.iff, kpair.π₁.defined.iff,
        indexedUnion_defines.iff, unionCoverCode_defines.iff, kpair.defined.iff,
        Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]
      exact ⟨fun cases => cases.elim And.right (fun other => (other.1 next).elim),
        fun eq => .inl ⟨next, eq⟩⟩
    · rw [ite_eq_right next]
      simp [stageCoverNextDef, zero, inhabited, empty.iff, sUnion.defined.iff, succ.defined.iff,
        lh.defined.iff, znth.defined.iff, successorCoverState_defines.iff, kpair.π₁.defined.iff,
        indexedUnion_defines.iff, unionCoverCode_defines.iff,
        kpair.defined.iff, Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]
      exact ⟨fun cases => cases.elim (fun other => (next other.1).elim) And.right,
        fun eq => .inr ⟨next, eq⟩⟩

private def stageCoverBlueprint : OpenTuring.SetTheory.Recursion.RecursionBlueprint 2 := ⟨stageCoverNextDef⟩

private noncomputable def stageCoverConstruction : OpenTuring.SetTheory.Recursion.Construction V stageCoverBlueprint where
  map params prior := stageCoverNext (params 0) (params 1) prior
  map_defined := stageCoverNext_defines

private theorem stageCoverNext_definable (data initial : V) : ℒₛₑₜ-function₁[V] (stageCoverNext data initial) :=
  (stageCoverConstruction (V := V)).map_definable ![data, initial]

noncomputable def stageCoverAt (index data start : V) : V :=
  (stageCoverConstruction (V := V)).result ![data,start] index

def stageCoverAtDef : SetTheorySemisentence 4 := stageCoverBlueprint.result_dfn

theorem stageCoverAt_defines : ℒₛₑₜ-function₃[V] (stageCoverAt : V → V → V → V) via stageCoverAtDef :=
  (stageCoverConstruction (V := V)).result_defined

private theorem stageCoverAt_eq_nth {index data start trace : V} (run : IsAttempt (stageCoverNext data start) trace)
    (inside : index ∈ lh trace) : znth trace index = stageCoverAt index data start :=
  (stageCoverConstruction (V := V)).result_eq_of_mem ![data,start] index run (run.1.znth inside)

private theorem prior_reads {f i j : V} (seq : Seq f) (within : i ∈ lh f) (earlier : j ∈ i) :
    znth (f ↾ i) j = znth f j ∧ value (f ↾ i) j = znth f j := by
  letI : IsOrdinal i := (isOrdinal_lh f).of_mem within
  have bound : i ⊆ lh f := (isOrdinal_lh f).toIsTransitive.transitive i within
  have edge : (⟨j, znth f j⟩ₖ : V) ∈ f ↾ i := kpair_mem_restrict_iff.mpr ⟨seq.znth (bound j earlier), earlier⟩
  letI : IsFunction (f ↾ i) := (seq.restrict bound).IsFunction
  exact ⟨(seq.restrict bound).znth_eq_of_mem edge, value_of_entry edge⟩

variable {X : V} [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "Point" => ConstructiblePoint X

private theorem descriptor_bounds (C : Point) (γ : Ordinal V) (closed : OpenTuring.SetTheory.Rank.SuccClosed γ)
    (naturals : (ω : V) ⊆ cumulativeLevel (γ : V)) (carrier : C.val = cumulativeLevel (γ.succ : V)) {S y : Point}
    (hy : y ∈ definableSubsets S) : ∃ w ∈ C, IsFormulaWord w ∧ ∃ i ∈ lh w, ∃ args ∈ tupleUniverse S,
      nodeArity w i = SetTheory.succ (lh args) ∧ ∀ a ∈ S, a ∈ y ↔ Satisfies S w i (args ⁀' a) := by
  have actual : y.val ∈ definableSubsets S.val := (definableSubsets_val S) ▸ hy
  exact carrier_definition C γ closed naturals carrier ((mem_definableSubsets _ _).mp actual).2

set_option maxHeartbeats 600000 in
private theorem history_covers (C : Point)
    (descriptors : ∀ {S y : Point}, y ∈ definableSubsets S →
      ∃ w ∈ C, IsFormulaWord w ∧ ∃ i ∈ lh w, ∃ args ∈ tupleUniverse S,
        nodeArity w i = SetTheory.succ (lh args) ∧ ∀ a ∈ S, a ∈ y ↔ Satisfies S w i (args ⁀' a))
    {pairs ct cc cw start f : Point} (populated : IsNonempty C)
    (pairGraph : pairs ∈ (C ×ˢ C) ^ C) (pairOnto : range pairs = C ×ˢ C)
    (cTuples : CoverCode C (tupleUniverse C) ct)
    (cSelf : CoverCode C C cc) (cOmega : CoverCode C (ω : Point) cw)
    (baseCover : ∃ S p : Point, start = ⟨S, p⟩ₖ ∧ CoverCode C S p)
    (records : IsAttempt (stageCoverNext (⟨C, pairs, ct, cc, cw⟩ₖ : Point) start) f) :
    ∀ i ∈ lh f, ∃ S p : Point, znth f i = ⟨S, p⟩ₖ ∧ CoverCode C S p := by
  let data : Point := ⟨C, pairs, ct, cc, cw⟩ₖ
  let P (i : Point) := i ∈ lh f → ∃ S p : Point, znth f i = ⟨S, p⟩ₖ ∧ CoverCode C S p
  have defined : ℒₛₑₜ-predicate P := by
    letI := coverCode_definable (V := Point)
    have shape : (ℒₛₑₜ).Definable (fun v : Fin 3 → Point => znth f (v 2) = ⟨v 1, v 0⟩ₖ) := by
      definability
    have checked : (ℒₛₑₜ).Definable (fun v : Fin 3 → Point => CoverCode C (v 1) (v 0)) :=
      DefinableRel₃.comp (P := CoverCode) (DefinableFunction.const C)
        (DefinableFunction.projection 1) (DefinableFunction.projection 0)
    have codes : (ℒₛₑₜ).Definable (fun v : Fin 2 → Point =>
        ∃ p : Point, znth f (v 1) = ⟨v 0, p⟩ₖ ∧ CoverCode C (v 0) p) :=
      Definable.exs (shape.and checked)
    have inDomain : (ℒₛₑₜ).Definable (fun v : Fin 1 → Point => v 0 ∈ lh f) :=
      DefinableRel.comp (P := Membership.mem) (DefinableFunction.const (lh f))
        (DefinableFunction.projection 0)
    exact Definable.imp inDomain (Definable.exs codes)
  have each : ∀ i : Ordinal Point, P (i : Point) := by
    apply transfinite_induction P defined
    intro i earlier hi
    let prior := f ↾ (i : Point)
    have sub : (i : Point) ⊆ lh f := (isOrdinal_lh f).toIsTransitive.transitive _ hi
    have len : lh prior = (i : Point) := records.1.lh_restrict sub
    have reads : znth f (i : Point) = stageCoverNext data start prior :=
      (records.2 _ hi _).mp (records.1.znth hi)
    change ∃ S p : Point, znth f (i : Point) = ⟨S, p⟩ₖ ∧ CoverCode C S p
    rw [reads]
    by_cases zero : (i : Point) = ∅
    · simpa only [stageCoverNext, len, zero, ite_true] using baseCover
    by_cases next : (i : Point) = SetTheory.succ (⋃ˢ (i : Point))
    · let j := ⋃ˢ (i : Point)
      have jIn : j ∈ (i : Point) := next.symm ▸ mem_succ_self j
      have priorRead : znth prior j = znth f j := (prior_reads records.1 hi jIn).1
      obtain ⟨S, code, eq, previous⟩ := earlier ((i.ordinal.of_mem jIn).toOrdinal) jIn (sub j jIn)
      let output := successorCoverState data (⟨S, code⟩ₖ : Point)
      have result := successorCoverState_spec populated pairGraph pairOnto cTuples cSelf cOmega previous
        (fun y hy => descriptors (S := S) (y := y) hy)
      have stage : kpair.π₁ output = definableSubsets S := result.1
      have tag : (⟨kpair.π₁ output, kpair.π₂ output⟩ₖ : Point) = output := by simp [output, successorCoverState]
      refine ⟨definableSubsets S, kpair.π₂ output, ?_, result.2⟩
      rw [stageCoverNext, len, ite_eq_right zero, ite_eq_left next]
      change successorCoverState data (znth prior j) = ⟨definableSubsets S, kpair.π₂ output⟩ₖ
      have named : znth f j = (⟨S, code⟩ₖ : Point) := eq
      rw [priorRead, named]
      exact stage ▸ tag.symm
    · have previous (j : Point) (hj : j ∈ (i : Point)) : IsOrdinal (indexedLength prior j) ∧
          indexedGraph prior j ∈ (indexedSet prior j) ^ (C ×ˢ indexedLength prior j) ∧
          range (indexedGraph prior j) = indexedSet prior j := by
        obtain ⟨S, p, tag, known⟩ := earlier ((i.ordinal.of_mem hj).toOrdinal) hj (sub j hj)
        have atJ : value prior j = znth f j := (prior_reads records.1 hi hj).2
        have named : znth f j = (⟨S, p⟩ₖ : Point) := tag
        rw [indexedLength, indexedGraph, indexedSet, atJ, named]
        simpa only [kpair.π₁_kpair, kpair.π₂_kpair, CoverCode] using known
      refine ⟨indexedUnion (i : Point) prior, unionCoverCode C (i : Point) prior, ?_, unionCoverCode_spec i previous⟩
      rw [stageCoverNext, len, ite_eq_right zero, ite_eq_right next]
      simp only [data, kpair.π₁_kpair]
  intro i hi
  exact each (((isOrdinal_lh f).of_mem hi).toOrdinal) hi

private theorem ambient_stage_of_history {data start f : Point} (initial : (kpair.π₁ start).val = relativeConstructibleStage X (∅ : V))
    (records : IsAttempt (stageCoverNext data start) f) :
    ∀ i ∈ lh f.val, kpair.π₁ (znth f.val i) = relativeConstructibleStage X i := by
  let P (i : V) := i ∈ lh f.val → kpair.π₁ (znth f.val i) = relativeConstructibleStage X i
  have defined : ℒₛₑₜ-predicate[V] P := by
    have levels := (relativeConstructibleStage_defines (V := V)).to_definable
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
    have read : znth f p = stageCoverNext data start prior := (records.2 _ hp _).mp (records.1.znth hp)
    have nth : (znth f p).val = znth f.val (i : V) := class_nth_val records.1 hp
    change kpair.π₁ (znth f.val (i : V)) = relativeConstructibleStage X (i : V)
    rw [← nth, ← class_pi1_val, read]
    by_cases zero : p = ∅
    · have index : (i : V) = ∅ := (congrArg Subtype.val zero).trans TransitiveClass.empty_val
      simpa only [stageCoverNext, len, zero, ite_true, index] using initial
    by_cases next : p = SetTheory.succ (⋃ˢ p)
    · let j := ⋃ˢ p
      have jIn : j ∈ p := next.symm ▸ mem_succ_self j
      have jPast : j ∈ lh f := sub j jIn
      have jInV : j.val ∈ (i : V) := jIn
      let β := (IsOrdinal.of_mem jInV).toOrdinal
      have correct := earlier β jInV (class_lh_val f ▸ (show j.val ∈ (lh f).val from jPast))
      let previous := kpair.π₁ (znth f j)
      have priorVal : previous.val = relativeConstructibleStage X (β : V) := by
        exact (class_pi1_val (znth f j)).trans
          ((congrArg kpair.π₁ (class_nth_val records.1 jPast)).trans correct)
      have level : (i : V) = SetTheory.succ (β : V) :=
        (congrArg Subtype.val next).trans (TransitiveClass.succ_val j)
      have stage : relativeConstructibleStage X (i : V) = definableSubsets (relativeConstructibleStage X (β : V)) :=
        (congrArg (relativeConstructibleStage X) level).trans (stage_successor X β)
      rw [stageCoverNext, len, ite_eq_right zero, ite_eq_left next]
      change (kpair.π₁ (successorCoverState data (znth prior j))).val = relativeConstructibleStage X (i : V)
      rw [(prior_reads records.1 hp jIn).1]
      simp only [successorCoverState, kpair.π₁_kpair]
      change (definableSubsets previous).val = relativeConstructibleStage X (i : V)
      rw [definableSubsets_val, priorVal, stage]
    · have nonzero : (i : V) ≠ ∅ := fun e => zero (Subtype.ext (e.trans TransitiveClass.empty_val.symm))
      have limit : (i : V) ≠ SetTheory.succ (⋃ˢ (i : V)) := fun e => next (Subtype.ext (by
        rw [TransitiveClass.succ_val, class_sUnion_val]; exact e))
      have previous (j : Point) (h : j ∈ p) : (indexedSet prior j).val = relativeConstructibleStage X j.val := by
        have jIn : j ∈ lh f := sub j h
        have jInV : j.val ∈ (i : V) := h
        have correct := earlier ((IsOrdinal.of_mem jInV).toOrdinal) jInV (class_lh_val f ▸ (show j.val ∈ (lh f).val from jIn))
        have atJ : value prior j = znth f j := (prior_reads records.1 hp h).2
        rw [indexedSet, atJ, class_pi1_val, class_nth_val records.1 jIn]
        exact correct
      rw [stageCoverNext, len, ite_eq_right zero, ite_eq_right next, kpair.π₁_kpair]
      apply mem_ext_iff.mpr
      intro x
      rw [mem_stage_limit X i nonzero limit]
      constructor
      · intro found
        let y : Point := ⟨x, class_mem (indexedUnion p prior).property found⟩
        obtain ⟨j, hj, applies⟩ := mem_indexedUnion.mp (show y ∈ indexedUnion p prior from found)
        exact ⟨j.val, hj, previous j hj ▸ applies⟩
      · rintro ⟨j, hj, applies⟩
        let q : Point := ⟨j, class_mem p.property hj⟩
        have found : x ∈ (indexedSet prior q).val := (previous q hj).symm ▸ applies
        let y : Point := ⟨x, class_mem (indexedSet prior q).property found⟩
        exact (mem_indexedUnion.mpr ⟨q, hj, found⟩ : y ∈ indexedUnion p prior)
  intro i hi
  exact each (((isOrdinal_lh f.val).of_mem hi).toOrdinal) hi

/-- The uniformly defined recursion enumerates each stage from its
fixed input charts. The carrier may belong to a larger class. -/
theorem stage_cover_from_charts (C : Point)
    (descriptors : ∀ {S y : Point}, y ∈ definableSubsets S →
      ∃ w ∈ C, IsFormulaWord w ∧ ∃ i ∈ lh w, ∃ args ∈ tupleUniverse S,
        nodeArity w i = SetTheory.succ (lh args) ∧ ∀ a ∈ S, a ∈ y ↔ Satisfies S w i (args ⁀' a))
    {pairs ct cc cw base : Point} (populated : IsNonempty C)
    (pairGraph : pairs ∈ (C ×ˢ C) ^ C) (pairOnto : range pairs = C ×ˢ C)
    (cTuples : CoverCode C (tupleUniverse C) ct) (cSelf : CoverCode C C cc) (cOmega : CoverCode C (ω : Point) cw)
    (baseCover : CoverCode C (⟨relativeConstructibleStage X ((⊥ : Ordinal V) : V), stage_in_class X ⊥⟩ : Point) base)
    (β : Ordinal V) :
    let S := (⟨relativeConstructibleStage X (β : V), stage_in_class X β⟩ : Point)
    let initial := (⟨(⟨relativeConstructibleStage X ((⊥ : Ordinal V) : V), stage_in_class X ⊥⟩ : Point), base⟩ₖ : Point)
    let atStage := stageCoverAt (⟨β,OpenTuring.SetTheory.Classes.ordinal_in_class X β⟩ : Point) (⟨C,pairs,ct,cc,cw⟩ₖ : Point) initial
    kpair.π₁ atStage = S ∧ CoverCode C S (kpair.π₂ atStage) := by
  let S : Point := ⟨relativeConstructibleStage X ((⊥ : Ordinal V) : V), stage_in_class X ⊥⟩
  let start : Point := ⟨S, base⟩ₖ
  have tag : (kpair.π₁ start).val = relativeConstructibleStage X (∅ : V) := by simp [start, S]
  let data : Point := ⟨C, pairs, ct, cc, cw⟩ₖ
  let level : Point := ⟨β, OpenTuring.SetTheory.Classes.ordinal_in_class X β⟩
  let β' := ((TransitiveClass.ordinal_iff level).mpr β.ordinal).toOrdinal
  obtain ⟨f, attempt, length⟩ := Replacement.attempt_function_exists (stageCoverNext data start)
    (stageCoverNext_definable data start) β'.succ
  have hi : level ∈ lh f := length.symm ▸ mem_succ_self level
  obtain ⟨A, code, named, cover⟩ := history_covers C descriptors populated pairGraph pairOnto
    cTuples cSelf cOmega ⟨S, base, rfl, baseCover⟩ attempt level hi
  have inside : (β : V) ∈ lh f.val := (class_lh_val f) ▸ (show (β : V) ∈ (lh f).val from hi)
  have stage := ambient_stage_of_history tag attempt (β : V) inside
  have reads : (kpair.π₁ (znth f level)).val = A.val := by rw [named, kpair.π₁_kpair]
  rw [class_pi1_val, class_nth_val attempt.1 hi] at reads
  have same : A = (⟨relativeConstructibleStage X (β : V), stage_in_class X β⟩ : Point) :=
    Subtype.ext (reads.symm.trans stage)
  have computes : stageCoverAt level data start = (⟨A,code⟩ₖ : Point) :=
    (stageCoverAt_eq_nth attempt hi).symm.trans named
  change kpair.π₁ (stageCoverAt level data start) = _ ∧ CoverCode C _ (kpair.π₂ (stageCoverAt level data start))
  rw [computes, kpair.π₁_kpair, kpair.π₂_kpair, ← same]
  exact ⟨rfl, cover⟩

/-- A full ambient rank supplies the formula descriptors for the stage charts. -/
theorem stage_cover_from_data (C : Point) (γ : Ordinal V) (closed : OpenTuring.SetTheory.Rank.SuccClosed γ)
    (naturals : (ω : V) ⊆ cumulativeLevel (γ : V)) (carrier : C.val = cumulativeLevel (γ.succ : V))
    {pairs ct cc cw base : Point} (populated : IsNonempty C)
    (pairGraph : pairs ∈ (C ×ˢ C) ^ C) (pairOnto : range pairs = C ×ˢ C)
    (cTuples : CoverCode C (tupleUniverse C) ct) (cSelf : CoverCode C C cc) (cOmega : CoverCode C (ω : Point) cw)
    (baseCover : CoverCode C (⟨relativeConstructibleStage X ((⊥ : Ordinal V) : V), stage_in_class X ⊥⟩ : Point) base)
    (β : Ordinal V) :
    let S := (⟨relativeConstructibleStage X (β : V), stage_in_class X β⟩ : Point)
    let initial := (⟨(⟨relativeConstructibleStage X ((⊥ : Ordinal V) : V), stage_in_class X ⊥⟩ : Point), base⟩ₖ : Point)
    let atStage := stageCoverAt (⟨β,OpenTuring.SetTheory.Classes.ordinal_in_class X β⟩ : Point) (⟨C,pairs,ct,cc,cw⟩ₖ : Point) initial
    kpair.π₁ atStage = S ∧ CoverCode C S (kpair.π₂ atStage) :=
  stage_cover_from_charts C (descriptor_bounds C γ closed naturals carrier) populated pairGraph pairOnto
    cTuples cSelf cOmega baseCover β

/-- A cover of the initial stage propagates to every later stage by ordinal recursion. -/
theorem all_stages_covered (C : Point) (γ : Ordinal V) (closed : OpenTuring.SetTheory.Rank.SuccClosed γ)
    (naturals : (ω : V) ⊆ cumulativeLevel (γ : V)) (carrier : C.val = cumulativeLevel (γ.succ : V))
    (initial : OrdinalCover C (⟨relativeConstructibleStage X ((⊥ : Ordinal V) : V), stage_in_class X ⊥⟩ : Point))
    (β : Ordinal V) :
    OrdinalCover C (⟨relativeConstructibleStage X (β : V), stage_in_class X β⟩ : Point) := by
  obtain ⟨_, baseCover⟩ := initial.exists_code
  have emptyC : (∅ : V) ∈ C.val := by
    rw [carrier, OpenTuring.SetTheory.Rank.level_succ, mem_power_iff]
    exact empty_subset _
  have populated : IsNonempty C := ⟨⟨∅, class_mem C.property emptyC⟩, emptyC⟩
  obtain ⟨pairs, pairGraph, pairOnto⟩ := RankStage.class_carrier_square C γ closed naturals carrier
  have carrierTuples : OrdinalCover C (tupleUniverse C) := by
    rw [tupleUniverse_eq_histories]
    have rankIn : OpenTuring.SetTheory.Classes.RelativeConstructible X (cumulativeLevel (γ.succ : V)) :=
      carrier ▸ C.property
    obtain ⟨g, graph, onto⟩ := carrier_enumerates_finite_sequences γ closed naturals rankIn
    have name : (⟨cumulativeLevel (γ.succ : V), rankIn⟩ : Point) = C := Subtype.ext carrier.symm
    exact ⟨Ordinal.ω (V := Point), g, name ▸ graph, name ▸ onto⟩
  obtain ⟨ct, cTuples⟩ := carrierTuples.exists_code
  obtain ⟨cc, cSelf⟩ := (OrdinalCover.carrier C).exists_code
  obtain ⟨cw, cOmega⟩ := (OrdinalCover.ordinal C populated (Ordinal.ω (V := Point))).exists_code
  exact (stage_cover_from_data C γ closed naturals carrier populated pairGraph pairOnto
    cTuples cSelf cOmega baseCover β).2.cover

/-- The rank carrier itself covers every stage of its relative
constructible class. -/
theorem all_stages_enumerable (γ : Ordinal V) (closed : OpenTuring.SetTheory.Rank.SuccClosed γ)
    (naturals : (ω : V) ⊆ cumulativeLevel (γ : V)) (carrier : X = cumulativeLevel (γ.succ : V))
    (β : Ordinal V) : StageEnumerable X β := by
  have emptyX : (∅ : V) ∈ X := by
    rw [carrier, OpenTuring.SetTheory.Rank.level_succ, mem_power_iff]
    exact empty_subset _
  have transitive : IsTransitive X := carrier.symm ▸ OpenTuring.SetTheory.Rank.level_transitive γ.succ
  exact all_stages_covered (basePoint X) γ closed naturals carrier
    (base_stage_enumerable transitive ⟨∅, emptyX⟩) β

end OpenTuring.SetTheory.RelativeHierarchy
