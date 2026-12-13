module
public import OpenTuring.SetTheory.Classes.Coded.DefinableHull
public import OpenTuring.SetTheory.Classes.Coded.MapOperations
public import Mathlib.Tactic.FinCases

public section


open OpenTuring.OmegaInterpretation


open OpenTuring.SetTheory.Coding.FormulaWords (arityDef formulaWordDef tupleUniverseDef)

open OpenTuring.SetTheory
namespace OpenTuring.SetTheory.RelativeHierarchy

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Elementary)
open OpenTuring.SetTheory.Coding.AssignmentCode (At)
open OpenTuring.SetTheory.Coding.SetAssignments (ReadsTuple at_iff_mem_kpair readsTuple_defines)

open OpenTuring.SetTheory.Coding.FormulaWords (readsTupleDef)
open OpenTuring.SetTheory.Coding.FormulaWords

open OpenTuring.SetTheory.Graphs (boundedRelationGraph boundedRelationGraph_reads mem_boundedRelationGraph)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "E" => (fun (a b : V) => a ∈ b)

private def numericWordDef : SetTheorySemisentence 1 :=
  “word. ∃ len N, !lh.dfn len word ∧ !isω N ∧
    ∀ i ∈ len, ∃ a ∈ N, ∃ k ∈ N, ∃ b ∈ N, ∃ c ∈ N, ∃ r u v,
      !znth.dfn r word i ∧ !kpair.dfn r a u ∧ !kpair.dfn u k v ∧ !kpair.dfn v b c”

private theorem numericWord_defines : Defined (fun v : Fin 1 → V => NumericWord (v 0)) numericWordDef :=
  .mk fun v => by simp [numericWordDef, NumericWord, nodeRecord, lh.defined.iff, ω.defined.iff,
    znth.defined.iff, kpair.defined.iff, Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

theorem map_finite_tuple {j : V → V} (elementary : Elementary E j)
    (fixed : ∀ i ∈ (ω : V), j i = i) {args : V} (seq : Seq args) (finite : lh args ∈ (ω : V)) :
    Seq (j args) ∧ lh (j args) = lh args ∧ ∀ i ∈ lh args, znth (j args) i = j (znth args i) :=
  SetTheoryMap.sequence elementary seq (fixed _ finite) fun i hi =>
    fixed i ((show IsTransitive (ω : V) from inferInstance).transitive _ finite _ hi)

theorem map_numeric_word {j : V → V} (elementary : Elementary E j)
    (fixed : ∀ i ∈ (ω : V), j i = i) {word : V}
    (formed : IsFormulaWord word) (numeric : NumericWord word) : j word = word := by
  obtain ⟨seq, length, entries⟩ := map_finite_tuple elementary fixed formed.1 formed.2.1
  have pair (x y : V) : j (⟨x, y⟩ₖ : V) = ⟨j x, j y⟩ₖ :=
    SetTheoryMap.preservesFunction elementary kpair.defined ![x, y]
  apply seq.lh_ext formed.1 length
  intro i x y left right
  have hi := formed.1.lt_lh_of_mem right
  obtain ⟨a, ha, k, hk, b, hb, c, hc, record⟩ := numeric i hi
  have keeps : j (znth word i) = znth word i := by
    rw [record]
    simp only [nodeRecord, pair, fixed _ ha, fixed _ hk, fixed _ hb, fixed _ hc]
  rw [← seq.znth_eq_of_mem left, ← formed.1.znth_eq_of_mem right, entries i hi, keeps]

/-- Read a hull-map edge from a normalized query and the image of
its parameter tuple under the supplied graph. -/
@[expose] def HullReads (S T D g x y : V) : Prop :=
  y ∈ T ∧ ∃ word, IsFormulaWord word ∧ NumericWord word ∧ ∃ i ∈ lh word,
    ∃ args ∈ tupleUniverse D, nodeArity word i = SetTheory.succ (lh args) ∧ QueryDetermines S word i args x ∧
      ∃ images, ReadsTuple g args images ∧ QueryDetermines T word i images y

def hullReadsDef : SetTheorySemisentence 6 :=
  “S T D g x y. y ∈ T ∧ ∃ word len, !formulaWordDef word ∧ !numericWordDef word ∧ !lh.dfn len word ∧
    ∃ i ∈ len, ∃ args n a, !tupleUniverseDef D args ∧ !lh.dfn n args ∧ !succ.dfn a n ∧ !arityDef a word i ∧
      !queryDeterminesDef S word i args x ∧ ∃ images, !readsTupleDef g args images ∧ !queryDeterminesDef T word i images y”

theorem hullReads_defines :
    Defined (fun v : Fin 6 → V => HullReads (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) hullReadsDef :=
  .mk fun v => by simp [hullReadsDef, HullReads, formulaWord_defines.iff, numericWord_defines.iff,
    lh.defined.iff, tupleUniverse_defines.iff, succ.defined.iff, arity_defines.iff, queryDetermines_defines.iff,
    readsTuple_defines.iff, eq_comm, Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

/-- The map on the parameters determines the entire hull restriction.
Both structures and the parameter graph are set parameters. -/
theorem hullReads_iff_map {j : V → V} (elementary : Elementary E j)
    (fixed : ∀ i ∈ (ω : V), j i = i) {S D g x y : V} [IsFunction g]
    (graph : ∀ a ∈ D, At E g a (j a)) (hx : x ∈ definableHull D S) :
    HullReads S (j S) D g x y ↔ y = j x := by
  have transfer {w i args : V} (formed : IsFormulaWord w) (numeric : NumericWord w) (index : i ∈ lh w)
      (determines : QueryDetermines S w i args x) : QueryDetermines (j S) w i (j args) (j x) := by
    have mapped := (SetTheoryMap.relation elementary queryDetermines_defines ![S, w, i, args, x]).mp determines
    change QueryDetermines (j S) (j w) (j i) (j args) (j x) at mapped
    have iNat := (show IsTransitive (ω : V) from inferInstance).transitive _ formed.2.1 _ index
    rwa [map_numeric_word elementary fixed formed numeric, fixed _ iNat] at mapped
  have image {args : V} (inside : args ∈ tupleUniverse D) : ReadsTuple g args (j args) := by
    obtain ⟨seq, finite, entries⟩ := (mem_tupleUniverse D args).mp inside
    obtain ⟨out, length, slots⟩ := map_finite_tuple elementary fixed seq finite
    refine ⟨out, length, fun i hi => ?_⟩
    rw [slots i hi]
    exact graph _ (entries _ (mem_range_of_kpair_mem (seq.znth hi)))
  constructor
  · rintro ⟨inTarget, w, wf, numeric, i, hi, args, argsIn, _, before, images, reads, after⟩
    have actual := image argsIn
    have same : images = j args := by
      apply reads.sequence.lh_ext actual.sequence (reads.length.trans actual.length.symm)
      intro n a b left right
      have hi := reads.length ▸ reads.sequence.lt_lh_of_mem left
      have first := reads.each n hi
      have second := actual.each n hi
      rw [reads.sequence.znth_eq_of_mem left] at first
      rw [actual.sequence.znth_eq_of_mem right] at second
      exact IsFunction.unique ((at_iff_mem_kpair _ _ _).mp first) ((at_iff_mem_kpair _ _ _).mp second)
    have sat := (after y inTarget).mpr rfl
    change Satisfies (j S) w i (images ⁀' y) at sat
    rw [same] at sat
    exact (transfer wf numeric hi before y inTarget).mp sat
  · rintro rfl
    obtain ⟨inside, w, wf, i, hi, args, argsIn, arity, before⟩ := mem_definableHull.mp hx
    let ωRank := Ordinal.ω (V := V)
    have closed : OpenTuring.SetTheory.Rank.SuccClosed ωRank := fun _ smaller => ω_succ_closed smaller
    obtain ⟨u, _, formed, length, arities, numeric, truth⟩ :=
      formula_word_in_carrier ωRank closed (OpenTuring.SetTheory.Rank.ordinal_subset_level ωRank) wf
    have read : QueryDetermines S u i args x := fun z hz => (truth S i _).trans (before z hz)
    have index : i ∈ lh u := length.symm ▸ hi
    exact ⟨(elementary.mem_iff x S).mp inside, u, formed, numeric, i, index, args, argsIn,
      (arities i hi).trans arity, read, j args, image argsIn, transfer formed numeric index read⟩

/-- The graph on a hull is formed by Separation from the two stages
and the graph on its defining parameters. -/
noncomputable def hullMapGraph (S T D g : V) : V :=
  boundedRelationGraph (definableHull D S) T (HullReads S T D g) (by
    let fields : Fin 6 → (Fin 2 → V) → V :=
      ![fun _ => S, fun _ => T, fun _ => D, fun _ => g, fun v => v 0, fun v => v 1]
    have each (i : Fin 6) : (ℒₛₑₜ).DefinableFunction (fields i) := by
      fin_cases i <;> simp only [fields] <;> definability
    exact (Definable.substitution (f := fields) (hullReads_defines (V := V)).to_definable each).of_iff fun v => by
      change HullReads S T D g (v 0) (v 1) ↔ HullReads (fields 0 v) (fields 1 v) (fields 2 v)
        (fields 3 v) (fields 4 v) (fields 5 v)
      rw [show fields 0 v = S from rfl, show fields 1 v = T from rfl, show fields 2 v = D from rfl,
        show fields 3 v = g from rfl, show fields 4 v = v 0 from rfl, show fields 5 v = v 1 from rfl])

theorem hullMapGraph_reads {S T D g x y : V} :
    (⟨x, y⟩ₖ : V) ∈ hullMapGraph S T D g ↔ x ∈ definableHull D S ∧ y ∈ T ∧ HullReads S T D g x y :=
  boundedRelationGraph_reads

private theorem mem_hullMapGraph {S T D g p : V} : p ∈ hullMapGraph S T D g ↔
    ∃ x ∈ definableHull D S, ∃ y ∈ T, p = (⟨x, y⟩ₖ : V) ∧ HullReads S T D g x y := by
  constructor
  · intro hp
    obtain ⟨_, x, y, rfl, _⟩ := mem_boundedRelationGraph.mp hp
    obtain ⟨hx, hy, reads⟩ := hullMapGraph_reads.mp hp
    exact ⟨x, hx, y, hy, rfl, reads⟩
  · rintro ⟨x, hx, y, hy, rfl, reads⟩
    exact hullMapGraph_reads.mpr ⟨hx, hy, reads⟩

def hullMapGraphDef : SetTheorySemisentence 5 :=
  “g S T D f. ∃ H, !definableHullDef H D S ∧ ∀ p,
    p ∈ g ↔ ∃ x ∈ H, ∃ y ∈ T, !kpair.dfn p x y ∧ !hullReadsDef S T D f x y”

theorem hullMapGraph_defines :
    DefinedFunction (fun v : Fin 4 → V => hullMapGraph (v 0) (v 1) (v 2) (v 3)) hullMapGraphDef := by
  refine .mk fun v => ?_
  change hullMapGraphDef.Evalb v ↔ v 0 = hullMapGraph (v 1) (v 2) (v 3) (v 4)
  rw [mem_ext_iff]
  simp [hullMapGraphDef, definableHull_defines.iff, kpair.defined.iff, hullReads_defines.iff,
    mem_hullMapGraph, Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

theorem hullMapGraph_spec {j : V → V} (elementary : Elementary E j)
    (fixed : ∀ i ∈ (ω : V), j i = i) {S D g : V} [IsFunction g] (reads : ∀ a ∈ D, At E g a (j a)) :
    hullMapGraph S (j S) D g ∈ j S ^ definableHull D S ∧
      ∀ x ∈ definableHull D S, ∀ y, (⟨x, y⟩ₖ : V) ∈ hullMapGraph S (j S) D g ↔ y = j x := by
  have readsJ (x : V) (hx : x ∈ definableHull D S) (y : V) :
      (⟨x, y⟩ₖ : V) ∈ hullMapGraph S (j S) D g ↔ y = j x := by
    have target := (elementary.mem_iff x S).mp (mem_definableHull.mp hx).1
    rw [hullMapGraph_reads, hullReads_iff_map elementary fixed reads hx]
    exact ⟨fun h => h.2.2, fun eq => ⟨hx, eq.symm ▸ target, eq⟩⟩
  refine ⟨mem_function.intro (fun p hp => (mem_boundedRelationGraph.mp hp).1) ?_, readsJ⟩
  intro x hx
  exact ⟨j x, (readsJ x hx _).mpr rfl, fun y h => (readsJ x hx y).mp h⟩

end OpenTuring.SetTheory.RelativeHierarchy
