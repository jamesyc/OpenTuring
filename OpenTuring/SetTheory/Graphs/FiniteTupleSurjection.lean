module
public import OpenTuring.SetTheory.Coding.TupleHistories
public import OpenTuring.SetTheory.Graphs.DefinableGraphs

public section

open OpenTuring.SetTheory.Coding.FormulaWords (tupleUniverse_eq_histories)

namespace OpenTuring.SetTheory.Graphs

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.FormulaWords (tupleUniverse tupleUniverse_defines mem_tupleUniverse)

open OpenTuring.SetTheory.Coding.FormulaWords (tupleUniverseDef)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private def TupleImage (map before after : V) : Prop :=
  Seq after ∧ lh after = lh before ∧
    ∀ i ∈ lh before, (⟨znth before i, znth after i⟩ₖ : V) ∈ map

private theorem finite_preimage {D S map t : V} (function : map ∈ S ^ D) (onto : range map = S)
    (tuple : t ∈ tupleUniverse S) : ∃ f ∈ tupleUniverse D, TupleImage map f t := by
  obtain ⟨seq, finite, bounded⟩ := (mem_tupleUniverse S t).mp tuple
  let P (n : V) := n ⊆ lh t → ∃ f, Seq f ∧ lh f = n ∧
    ∀ i ∈ n, (⟨znth f i, znth t i⟩ₖ : V) ∈ map
  have defined : ℒₛₑₜ-predicate[V] P := by unfold P; definability
  have prefixes : ∀ n ∈ (ω : V), P n := by
    apply naturalNumber_induction P defined
    · intro _
      refine ⟨∅, seq_empty, by simp [zero_def], fun i hi => ?_⟩
      rw [zero_def] at hi
      exact (not_mem_empty hi).elim
    · intro n _ previous available
      have prior : n ⊆ lh t := fun i hi => available i (mem_succ_iff.mpr (.inr hi))
      obtain ⟨f, fs, fn, edges⟩ := previous prior
      have place := available n (mem_succ_self n)
      have inRange := bounded _ (mem_range_of_kpair_mem (seq.znth place))
      obtain ⟨a, ax⟩ := mem_range_iff.mp (onto.symm ▸ inRange)
      let g := f ⁀' a
      have gs : Seq g := fs.seqCons a
      refine ⟨g, gs, by rw [fs.lh_seqCons, fn], fun i hi => ?_⟩
      rcases mem_succ_iff.mp hi with same | earlier
      · subst i
        have last := gs.znth_eq_of_mem (show (⟨n, a⟩ₖ : V) ∈ g from by
          rw [← fn]; exact Seq.mem_seqCons f a)
        exact last.symm ▸ ax
      · have old : i ∈ lh f := fn.symm ▸ earlier
        have same := gs.znth_eq_of_mem ((Seq.mem_seqCons_iff_of_lt old).mpr (fs.znth old))
        exact same.symm ▸ edges i earlier
  obtain ⟨f, fs, eq, edges⟩ := prefixes (lh t) finite (subset_refl _)
  refine ⟨f, (mem_tupleUniverse D f).mpr ⟨fs, eq.symm ▸ finite, ?_⟩,
    seq, eq.symm, fun i hi => edges i (eq ▸ hi)⟩
  intro y hy
  obtain ⟨i, iy⟩ := mem_range_iff.mp hy
  have edge := edges i (eq ▸ fs.lt_lh_of_mem iy)
  exact (fs.znth_eq_of_mem iy) ▸ (mem_of_mem_functions function edge).1

/-- An internal set surjection lifts an entire internally finite tuple.
The displayed graph entries are available to satisfaction transports. -/
theorem tuple_preimage_spec {D S map t : V} (function : map ∈ S ^ D) (onto : range map = S)
    (tuple : t ∈ tupleUniverse S) :
    ∃ f ∈ tupleUniverse D, Seq t ∧ lh t = lh f ∧
      ∀ i ∈ lh f, (⟨znth f i, znth t i⟩ₖ : V) ∈ map :=
  finite_preimage function onto tuple

def tupleUniverseValueDef : SetTheorySemisentence 2 := “out D. ∀ t, t ∈ out ↔ !tupleUniverseDef D t”

theorem tupleUniverseValue_defines : ℒₛₑₜ-function₁[V] (tupleUniverse : V → V) via tupleUniverseValueDef := by
  refine .mk fun v => ?_
  change tupleUniverseValueDef.Evalb v ↔ v 0 = tupleUniverse (v 1)
  rw [mem_ext_iff]
  simp [tupleUniverseValueDef, tupleUniverse_defines.iff, Matrix.comp_vecCons', Function.comp_def,
    Matrix.vec_single_eq_const]

private theorem tupleFromReads (S n : V) (finite : n ∈ (ω : V)) (F : V → V)
    (defined : ℒₛₑₜ-function₁[V] F) (bounded : ∀ i ∈ n, F i ∈ S) :
    ∃ t ∈ tupleUniverse S, lh t = n ∧ ∀ i ∈ n, znth t i = F i := by
  let t := functionGraphOver n F defined
  have fn : t ∈ S ^ n := functionGraphOver_function n S F defined bounded
  have seq : Seq t := ⟨IsFunction.of_mem fn, n, domain_eq_of_mem_function fn, IsOrdinal.nat finite⟩
  exact ⟨t, by rw [tupleUniverse_eq_histories, mem_historySpace]; exact ⟨n, finite, fn⟩,
    seq.lh_eq_of (domain_eq_of_mem_function fn), fun i hi => seq.znth_eq_of_mem
      ((functionGraphOver_apply n F defined i _).mpr ⟨hi, rfl⟩)⟩

private theorem parameterTuple_spec (S n p : V) (finite : n ∈ (ω : V))
    (F : V → V → V) (defined : ℒₛₑₜ-function₂[V] F) (bounded : ∀ i ∈ n, F p i ∈ S) :
    let t := parameterGraph F defined n p
    t ∈ tupleUniverse S ∧ lh t = n ∧ ∀ i ∈ n, znth t i = F p i := by
  let t := parameterGraph F defined n p
  have fn : t ∈ S ^ n := parameterGraph_function F defined n S p bounded
  have seq : Seq t := ⟨IsFunction.of_mem fn, n, domain_eq_of_mem_function fn, IsOrdinal.nat finite⟩
  exact ⟨by rw [tupleUniverse_eq_histories, mem_historySpace]; exact ⟨n, finite, fn⟩,
    seq.lh_eq_of (domain_eq_of_mem_function fn), fun i hi => seq.znth_eq_of_mem
      ((parameterGraph_apply F defined n p i _).mpr ⟨hi, rfl⟩)⟩

private noncomputable def tupleMapValue (p i : V) : V := value (kpair.π₁ p) (znth (kpair.π₂ p) i)

private def tupleMapValueDef : SetTheorySemisentence 3 :=
  “out p i. ∃ map tuple label, !kpair.π₁.dfn map p ∧ !kpair.π₂.dfn tuple p ∧
    !znth.dfn label tuple i ∧ !value.dfn out map label”

private theorem tupleMapValue_defines : ℒₛₑₜ-function₂[V] (tupleMapValue : V → V → V) via tupleMapValueDef :=
  .mk fun v => by simp [tupleMapValueDef, tupleMapValue, kpair.π₁.defined.iff, kpair.π₂.defined.iff,
    znth.defined.iff, value.defined.iff, Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

private theorem tupleMapValue_definable : ℒₛₑₜ-function₂[V] (tupleMapValue : V → V → V) :=
  tupleMapValue_defines.to_definable

noncomputable def tupleMap (map t : V) : V :=
  parameterGraph tupleMapValue tupleMapValue_definable (lh t) ⟨map, t⟩ₖ

/-- Fixed syntax for coordinatewise application of an internal function
graph to an internally finite tuple. -/
def tupleMapDef : SetTheorySemisentence 3 :=
  “out g t. ∃ length p, !lh.dfn length t ∧ !kpair.dfn p g t ∧ !(parameterGraphDef tupleMapValueDef) out length p”

theorem tupleMap_defines : ℒₛₑₜ-function₂[V] (tupleMap : V → V → V) via tupleMapDef := by
  have graph := parameterGraph_defines (tupleMapValue_defines (V := V))
  exact .mk fun v => by simp [tupleMapDef, tupleMap, lh.defined.iff, kpair.defined.iff, graph.iff,
    Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

theorem tupleMap_definable : ℒₛₑₜ-function₂[V] (tupleMap : V → V → V) :=
  tupleMap_defines.to_definable

noncomputable def tupleMapGraph (D map : V) : V := parameterGraph tupleMap tupleMap_definable (tupleUniverse D) map

def tupleMapGraphDef : SetTheorySemisentence 3 :=
  “out D map. ∃ T, !tupleUniverseValueDef T D ∧ !(parameterGraphDef tupleMapDef) out T map”

theorem tupleMapGraph_defines : ℒₛₑₜ-function₂[V] (tupleMapGraph : V → V → V) via tupleMapGraphDef := by
  have graph := parameterGraph_defines (tupleMap_defines (V := V))
  exact .mk fun v => by simp [tupleMapGraphDef, tupleMapGraph, tupleUniverseValue_defines.iff, graph.iff,
    Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

theorem tupleMapGraph_definable : ℒₛₑₜ-function₂[V] (tupleMapGraph : V → V → V) := tupleMapGraph_defines.to_definable

private theorem TupleImage.unique {map f t a : V} [IsFunction map]
    (one : TupleImage map f t) (two : TupleImage map f a) : t = a := by
  apply one.1.lh_ext two.1 (one.2.1.trans two.2.1.symm)
  intro i x y ix iy
  have inside : i ∈ lh f := one.2.1 ▸ one.1.lt_lh_of_mem ix
  exact (one.1.znth_eq_of_mem ix).symm.trans
    ((IsFunction.unique (one.2.2 i inside) (two.2.2 i inside)).trans (two.1.znth_eq_of_mem iy))

/-- The canonical tuple map reads each source coordinate through the
original internal function graph. -/
theorem tupleMap_spec {D S map f : V} (function : map ∈ S ^ D) (inside : f ∈ tupleUniverse D) :
    tupleMap map f ∈ tupleUniverse S ∧ Seq (tupleMap map f) ∧
      lh (tupleMap map f) = lh f ∧
      ∀ i ∈ lh f, (⟨znth f i, znth (tupleMap map f) i⟩ₖ : V) ∈ map := by
  let _ : IsFunction map := IsFunction.of_mem function
  obtain ⟨fs, finite, contents⟩ := (mem_tupleUniverse D f).mp inside
  have support (i : V) (available : i ∈ lh f) : znth f i ∈ D :=
    contents _ (mem_range_of_kpair_mem (fs.znth available))
  obtain ⟨bounded, length, mapping⟩ := parameterTuple_spec S (lh f) ⟨map, f⟩ₖ finite tupleMapValue
    tupleMapValue_definable (fun i hi => by
      have present : value map (znth f i) ∈ S :=
        (mem_of_mem_functions function (function_value_entry function (support i hi))).2
      simpa only [tupleMapValue, kpair.π₁_kpair, kpair.π₂_kpair] using present)
  have ts : Seq (tupleMap map f) := ((mem_tupleUniverse S _).mp bounded).1
  refine ⟨bounded, ts, length, fun i hi => ?_⟩
  have current : znth (tupleMap map f) i = value map (znth f i) := by
    simpa only [tupleMap, tupleMapValue, kpair.π₁_kpair, kpair.π₂_kpair] using mapping i hi
  rw [current]
  exact function_value_entry function (support i hi)

/-- A set surjection induces a surjection on internally finite tuples.
The map on tuples has a first-order definable graph. -/
theorem tupleMapGraph_spec {D S map : V} (function : map ∈ S ^ D) (onto : range map = S) :
    tupleMapGraph D map ∈ (tupleUniverse S) ^ (tupleUniverse D) ∧
      range (tupleMapGraph D map) = tupleUniverse S := by
  letI : IsFunction map := IsFunction.of_mem function
  have computes (f : V) (inside : f ∈ tupleUniverse D) : tupleMap map f ∈ tupleUniverse S ∧
      TupleImage map f (tupleMap map f) := tupleMap_spec function inside
  have graph : tupleMapGraph D map ∈ (tupleUniverse S) ^ (tupleUniverse D) := by
    unfold tupleMapGraph
    exact parameterGraph_function tupleMap tupleMap_definable _ _ map (fun f hf => (computes f hf).1)
  refine ⟨graph, mem_ext_iff.mpr fun t => ?_⟩
  constructor
  · intro ht
    obtain ⟨f, atT⟩ := mem_range_iff.mp ht
    exact (mem_of_mem_functions graph atT).2
  · intro ht
    obtain ⟨f, hf, mapped⟩ := finite_preimage function onto ht
    have entry : (⟨f, t⟩ₖ : V) ∈ tupleMapGraph D map := by
      unfold tupleMapGraph
      exact (parameterGraph_apply tupleMap tupleMap_definable _ map f t).mpr
        ⟨hf, mapped.unique (computes f hf).2⟩
    exact mem_range_of_kpair_mem entry

private def Zips (a b p : V) : Prop :=
  Seq p ∧ lh p = lh a ∧ ∀ i ∈ lh a, znth p i = (⟨znth a i, znth b i⟩ₖ : V)

private noncomputable def zipEntry (p i : V) : V := ⟨znth (kpair.π₁ p) i, znth (kpair.π₂ p) i⟩ₖ

private def zipEntryDef : SetTheorySemisentence 3 :=
  “out p i. ∃ a b x y, !kpair.π₁.dfn a p ∧ !kpair.π₂.dfn b p ∧
    !znth.dfn x a i ∧ !znth.dfn y b i ∧ !kpair.dfn out x y”

private theorem zipEntry_defines : ℒₛₑₜ-function₂[V] (zipEntry : V → V → V) via zipEntryDef :=
  .mk fun v => by simp [zipEntryDef, zipEntry, kpair.π₁.defined.iff, kpair.π₂.defined.iff,
    znth.defined.iff, kpair.defined.iff, Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

private theorem zipEntry_definable : ℒₛₑₜ-function₂[V] (zipEntry : V → V → V) := zipEntry_defines.to_definable

private noncomputable def zipValue (p : V) : V := by
  classical
  exact if lh (kpair.π₁ p) = lh (kpair.π₂ p) then
    parameterGraph zipEntry zipEntry_definable (lh (kpair.π₁ p)) p else ∅

private def zipValueDef : SetTheorySemisentence 2 :=
  “out p. ∃ a b m n, !kpair.π₁.dfn a p ∧ !kpair.π₂.dfn b p ∧ !lh.dfn m a ∧ !lh.dfn n b ∧
    ((m = n ∧ !(parameterGraphDef zipEntryDef) out m p) ∨ (m ≠ n ∧ !isEmpty out))”

private theorem zipValue_defines : ℒₛₑₜ-function₁[V] (zipValue : V → V) via zipValueDef := by
  classical
  have empty : Defined (fun v : Fin 1 → V => v 0 = ∅) isEmpty :=
    .mk fun v => by simpa [isEmpty, SetTheory.IsEmpty] using (isEmpty_iff_eq_empty (x := v 0))
  have graph := parameterGraph_defines (zipEntry_defines (V := V))
  exact .mk fun v => by
    change zipValueDef.Evalb v ↔ v 0 = zipValue (v 1)
    by_cases equal : lh (kpair.π₁ (v 1)) = lh (kpair.π₂ (v 1))
    · rw [zipValue, ite_eq_left equal]
      simp [zipValueDef, equal, kpair.π₁.defined.iff, kpair.π₂.defined.iff, lh.defined.iff, graph.iff,
        empty.iff, Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]
    · rw [zipValue, ite_eq_right equal]
      simp [zipValueDef, equal, kpair.π₁.defined.iff, kpair.π₂.defined.iff, lh.defined.iff,
        empty.iff, Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

private def zipFunctionDef : SetTheorySemisentence 3 := “out ignored p. !zipValueDef out p”

private theorem zipFunction_defines : ℒₛₑₜ-function₂[V] (fun (_ : V) p => zipValue p) via zipFunctionDef :=
  .mk fun v => by simp [zipFunctionDef, zipValue_defines.iff, Matrix.comp_vecCons', Function.comp_def,
    Matrix.vec_single_eq_const]

private theorem zipFunction_definable : ℒₛₑₜ-function₂[V] (fun (_ : V) p => zipValue p) := by
  exact zipFunction_defines.to_definable

noncomputable def zippedTupleGraph (A B : V) : V :=
  parameterGraph (fun (_ : V) p => zipValue p) zipFunction_definable (tupleUniverse A ×ˢ tupleUniverse B) ∅

def zippedTupleGraphDef : SetTheorySemisentence 3 :=
  “out A B. ∃ ta tb both empty, !tupleUniverseValueDef ta A ∧ !tupleUniverseValueDef tb B ∧ !prod.dfn both ta tb ∧
    !isEmpty empty ∧ !(parameterGraphDef zipFunctionDef) out both empty”

theorem zippedTupleGraph_defines : ℒₛₑₜ-function₂[V] (zippedTupleGraph : V → V → V) via zippedTupleGraphDef := by
  have empty : Defined (fun v : Fin 1 → V => v 0 = ∅) isEmpty :=
    .mk fun v => by simpa [isEmpty, SetTheory.IsEmpty] using (isEmpty_iff_eq_empty (x := v 0))
  have graph := parameterGraph_defines (zipFunction_defines (V := V))
  exact .mk fun v => by simp [zippedTupleGraphDef, zippedTupleGraph, tupleUniverseValue_defines.iff,
    prod.defined.iff, empty.iff, graph.iff, Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

/-- The product of tuple spaces covers the tuple space of the product.
Tuples of distinct lengths are sent to the empty tuple. -/
theorem zippedTupleGraph_spec (A B : V) :
    zippedTupleGraph A B ∈ (tupleUniverse (A ×ˢ B)) ^ (tupleUniverse A ×ˢ tupleUniverse B) ∧
      range (zippedTupleGraph A B) = tupleUniverse (A ×ˢ B) := by
  let S := tupleUniverse (A ×ˢ B)
  have empty : (∅ : V) ∈ S := by
    exact (mem_tupleUniverse (A ×ˢ B) ∅).mpr ⟨seq_empty, by simp, by simp⟩
  have computes (a b : V) (ha : a ∈ tupleUniverse A) (hb : b ∈ tupleUniverse B) (eq : lh a = lh b) :
      zipValue (⟨a, b⟩ₖ : V) ∈ S ∧ Zips a b (zipValue ⟨a, b⟩ₖ) := by
    obtain ⟨aSeq, finite, boundsA⟩ := (mem_tupleUniverse A a).mp ha
    obtain ⟨bSeq, _, boundsB⟩ := (mem_tupleUniverse B b).mp hb
    obtain ⟨known, length, reads⟩ := parameterTuple_spec (A ×ˢ B) (lh a) ⟨a, b⟩ₖ finite zipEntry zipEntry_definable
      (fun i hi => by
        simp only [zipEntry, kpair.π₁_kpair, kpair.π₂_kpair, kpair_mem_iff]
        exact ⟨boundsA _ (mem_range_of_kpair_mem (aSeq.znth hi)),
          boundsB _ (mem_range_of_kpair_mem (bSeq.znth (eq ▸ hi)))⟩)
    let zipped := parameterGraph zipEntry zipEntry_definable (lh a) (⟨a, b⟩ₖ : V)
    have seq := ((mem_tupleUniverse (A ×ˢ B) zipped).mp known).1
    have specs : zipped ∈ S ∧ Zips a b zipped := ⟨known, seq, length, fun i hi => by
      simpa only [zipped, zipEntry, kpair.π₁_kpair, kpair.π₂_kpair] using reads i hi⟩
    simpa [zipValue, eq, zipped] using specs
  have contains (p : V) (hp : p ∈ tupleUniverse A ×ˢ tupleUniverse B) : zipValue p ∈ S := by
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.mp hp
    by_cases eq : lh a = lh b
    · exact (computes a b ha hb eq).1
    · simpa [zipValue, eq] using empty
  have graph : zippedTupleGraph A B ∈ S ^ (tupleUniverse A ×ˢ tupleUniverse B) := by
    unfold zippedTupleGraph
    exact parameterGraph_function (fun _ => zipValue) zipFunction_definable _ _ ∅ contains
  refine ⟨graph, mem_ext_iff.mpr fun t => ?_⟩
  constructor
  · intro inside
    obtain ⟨p, entry⟩ := mem_range_iff.mp inside
    exact (mem_of_mem_functions graph entry).2
  · intro inside
    obtain ⟨ts, finite, bounds⟩ := (mem_tupleUniverse (A ×ˢ B) t).mp inside
    have pair (i : V) (hi : i ∈ lh t) : znth t i ∈ A ×ˢ B := bounds _ (mem_range_of_kpair_mem (ts.znth hi))
    have components (i : V) (hi : i ∈ lh t) : kpair.π₁ (znth t i) ∈ A ∧ kpair.π₂ (znth t i) ∈ B ∧
        (⟨kpair.π₁ (znth t i), kpair.π₂ (znth t i)⟩ₖ : V) = znth t i := by
      obtain ⟨a, ha, b, hb, eq⟩ := mem_prod_iff.mp (pair i hi)
      simp [eq, ha, hb]
    obtain ⟨a, inA, la, ra⟩ := tupleFromReads A (lh t) finite (fun i => kpair.π₁ (znth t i))
      (by definability) (fun i hi => (components i hi).1)
    obtain ⟨b, inB, lb, rb⟩ := tupleFromReads B (lh t) finite (fun i => kpair.π₂ (znth t i))
      (by definability) (fun i hi => (components i hi).2.1)
    have output := (computes a b inA inB (la.trans lb.symm)).2
    have same : t = zipValue (⟨a, b⟩ₖ : V) := by
      apply ts.lh_ext output.1 (la.symm.trans output.2.1.symm)
      intro i x y atX atY
      have pos := ts.lt_lh_of_mem atX
      rw [← ts.znth_eq_of_mem atX, ← output.1.znth_eq_of_mem atY, output.2.2 i (la.symm ▸ pos),
        ra i pos, rb i pos, (components i pos).2.2]
    have entry : (⟨(⟨a, b⟩ₖ : V), t⟩ₖ : V) ∈ zippedTupleGraph A B := by
      unfold zippedTupleGraph
      exact (parameterGraph_apply (fun _ => zipValue) zipFunction_definable _ ∅ ⟨a, b⟩ₖ t).mpr
        ⟨mem_prod_iff.mpr ⟨a, inA, b, inB, rfl⟩, same⟩
    exact mem_range_of_kpair_mem entry

end OpenTuring.SetTheory.Graphs
