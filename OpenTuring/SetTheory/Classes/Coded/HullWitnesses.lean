module
public import OpenTuring.SetTheory.Coding.SetSatisfaction
public import OpenTuring.SetTheory.Graphs.FiniteTupleSurjection
public import OpenTuring.SetTheory.Choice.OrdinalSelector

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.RelativeHierarchy

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.FormulaWords (tupleUniverse Satisfies satisfies_defines)
open OpenTuring.SetTheory.Graphs (tupleMapGraph tupleMapGraph_definable tupleMapGraph_spec value_of_entry functionGraphOver functionGraphOver_apply functionGraphOver_function)
open OpenTuring.SetTheory.Choice (definable_ordinal_selector)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- From a chart indexed by a carrier and an ordinal, keep one column
for each query. Its image includes a witness for every satisfiable
query, without choosing an individual point of the carrier. -/
private theorem witness_chart {C S D chart : V} (θ : Ordinal V) (positive : (∅ : V) ∈ (θ : V))
    (chartFn : chart ∈ S ^ (C ×ˢ (θ : V))) (onto : range chart = S)
    (R : V → V → Prop) (defined : ℒₛₑₜ-relation[V] R) :
    ∃ f ∈ S ^ (D ×ˢ C), ∀ d ∈ D, (∃ y ∈ S, R d y) →
      ∃ t ∈ C, ∃ y, (⟨(⟨d, t⟩ₖ : V), y⟩ₖ : V) ∈ f ∧ R d y := by
  let P (d a : V) := a ∈ (θ : V) ∧ ∃ t ∈ C, ∃ y ∈ S, (⟨(⟨t, a⟩ₖ : V), y⟩ₖ : V) ∈ chart ∧ R d y
  have candidateDef : ℒₛₑₜ-relation[V] P := by
    letI := defined
    unfold P
    definability
  obtain ⟨index, indexDef, selected⟩ := definable_ordinal_selector P candidateDef
  have below (d : V) : index d ∈ (θ : V) := by
    rcases selected d with h | h
    · exact h.2.1.1
    · exact h.2.symm ▸ positive
  let out (x : V) := value chart (⟨kpair.π₂ x, index (kpair.π₁ x)⟩ₖ : V)
  have outDef : ℒₛₑₜ-function₁[V] out := by
    letI := indexDef
    unfold out
    definability
  let f := functionGraphOver (D ×ˢ C) out outDef
  letI := IsFunction.of_mem chartFn
  have reads {d t y : V} (hit : (⟨(⟨t, index d⟩ₖ : V), y⟩ₖ : V) ∈ chart) :
      out (⟨d, t⟩ₖ : V) = y := by
    simp only [out, kpair.π₁_kpair, kpair.π₂_kpair, value_of_entry hit]
  have fn : f ∈ S ^ (D ×ˢ C) := functionGraphOver_function _ _ out outDef (by
    intro x hx
    obtain ⟨d, hd, t, ht, rfl⟩ := mem_prod_iff.mp hx
    have inDomain : (⟨t, index d⟩ₖ : V) ∈ C ×ˢ (θ : V) :=
      mem_prod_iff.mpr ⟨t, ht, index d, below d, rfl⟩
    obtain ⟨y, belongs, hit⟩ := exists_of_mem_function chartFn _ inDomain
    exact (reads hit).symm ▸ belongs)
  refine ⟨f, fn, fun d hd => ?_⟩
  rintro ⟨y, hy, accepts⟩
  obtain ⟨x, hit⟩ := mem_range_iff.mp (onto.symm ▸ hy)
  obtain ⟨t, ht, a, ha, rfl⟩ := mem_prod_iff.mp (mem_of_mem_functions chartFn hit).1
  have present : ∃ a, IsOrdinal a ∧ P d a := ⟨a, θ.ordinal.of_mem ha, ha, t, ht, y, hy, hit, accepts⟩
  obtain ⟨_, t', ht', z, _, atZ, okay⟩ :=
    ((selected d).resolve_right (fun none => none.1 present)).2.1
  have inDomain : (⟨d, t'⟩ₖ : V) ∈ D ×ˢ C := mem_prod_iff.mpr ⟨d, hd, t', ht', rfl⟩
  have target : (⟨(⟨d, t'⟩ₖ : V), z⟩ₖ : V) ∈ f :=
    (functionGraphOver_apply _ out outDef _ _).mpr ⟨inDomain, (reads atZ).symm⟩
  exact ⟨t', ht', z, target, okay⟩

private def HullQueryMatches (C S q y : V) : Prop :=
  let p := kpair.π₁ q
  let info := kpair.π₂ q
  let word := kpair.π₁ info
  let index := kpair.π₁ (kpair.π₂ info)
  let input := kpair.π₂ (kpair.π₂ info)
  Satisfies S word index (value (tupleMapGraph C p) input ⁀' y)

private theorem hullQueryMatches_definable (C S : V) : ℒₛₑₜ-relation[V] (HullQueryMatches C S) := by
  have sat := (satisfies_defines (V := V)).to_definable
  have map := tupleMapGraph_definable (V := V)
  unfold HullQueryMatches
  definability

/-- One witness graph serves all previous carrier charts. The previous
chart is part of the query, so the same witness graph can be reused at
every step of the internally finite hull construction. -/
theorem hull_witness_graph {C S chart : V} (θ : Ordinal V) (positive : (∅ : V) ∈ (θ : V))
    (chartFn : chart ∈ S ^ (C ×ˢ (θ : V))) (onto : range chart = S) :
    let labels := C ×ˢ ((ω : V) ×ˢ tupleUniverse C)
    ∃ h ∈ S ^ (((S ^ C) ×ˢ labels) ×ˢ C),
      ∀ p ∈ S ^ C, ∀ w ∈ C, ∀ i ∈ (ω : V), ∀ args ∈ tupleUniverse (range p),
        (∃ y ∈ S, Satisfies S w i (args ⁀' y)) →
        ∃ names ∈ tupleUniverse C, ∃ t ∈ C, ∃ y,
          (⟨names, args⟩ₖ : V) ∈ tupleMapGraph C p ∧
          (⟨(⟨(⟨p, w, i, names⟩ₖ : V), t⟩ₖ : V), y⟩ₖ : V) ∈ h ∧
          Satisfies S w i (args ⁀' y) := by
  let labels := C ×ˢ ((ω : V) ×ˢ tupleUniverse C)
  obtain ⟨h, fn, enough⟩ := witness_chart (D := (S ^ C) ×ˢ labels) θ positive chartFn onto
    (HullQueryMatches C S) (hullQueryMatches_definable C S)
  refine ⟨h, fn, fun p hp w hw i hi args inside hasWitness => ?_⟩
  obtain ⟨tuples, all⟩ := tupleMapGraph_spec (mem_function_range_of_mem_function hp) rfl
  obtain ⟨names, edge⟩ := mem_range_iff.mp (all.symm ▸ inside)
  have named := (mem_of_mem_functions tuples edge).1
  let packet : V := ⟨p, w, i, names⟩ₖ
  have inLabels : (⟨w, i, names⟩ₖ : V) ∈ labels :=
    mem_prod_iff.mpr ⟨w, hw, _, mem_prod_iff.mpr ⟨i, hi, names, named, rfl⟩, rfl⟩
  have inQueries : packet ∈ (S ^ C) ×ˢ labels :=
    mem_prod_iff.mpr ⟨p, hp, _, inLabels, rfl⟩
  letI := IsFunction.of_mem tuples
  have reads (y : V) : HullQueryMatches C S packet y ↔ Satisfies S w i (args ⁀' y) := by
    simp only [HullQueryMatches, packet, kpair.π₁_kpair, kpair.π₂_kpair, value_of_entry edge]
  obtain ⟨y, hy, witness⟩ := hasWitness
  obtain ⟨t, ht, z, atZ, valid⟩ := enough packet inQueries ⟨y, hy, (reads y).mpr witness⟩
  exact ⟨names, named, t, ht, z, edge, atZ, (reads z).mp valid⟩

/-- The next chart includes the old chart and reads the fixed witness
graph at queries formed from that old chart. -/
private noncomputable def hullStepValue (square head witnesses sentinel previous x : V) : V := by
  classical
  let tagged := value square x
  let t := kpair.π₂ tagged
  let inputs := value square t
  let label := value head (kpair.π₁ inputs)
  exact if kpair.π₁ tagged = sentinel then value previous t else
    value witnesses (⟨(⟨previous, label⟩ₖ : V), kpair.π₂ inputs⟩ₖ : V)

private theorem hullStepValue_definable (square head witnesses sentinel : V) :
    ℒₛₑₜ-function₂[V] (hullStepValue square head witnesses sentinel) := by
  let old (x : V) := kpair.π₁ (value square x) = sentinel
  let before (p x : V) := value p (kpair.π₂ (value square x))
  let expanded (p x : V) :=
    let inputs := value square (kpair.π₂ (value square x))
    let label := value head (kpair.π₁ inputs)
    value witnesses (⟨(⟨p, label⟩ₖ : V), kpair.π₂ inputs⟩ₖ : V)
  have whereOld : (ℒₛₑₜ).Definable (fun e : Fin 3 → V => old (e 2)) := by unfold old; definability
  have oldValue : (ℒₛₑₜ).Definable (fun e : Fin 3 → V => e 0 = before (e 1) (e 2)) := by
    unfold before
    definability
  have newValue : (ℒₛₑₜ).Definable (fun e : Fin 3 → V => e 0 = expanded (e 1) (e 2)) := by
    unfold expanded
    definability
  apply ((whereOld.and oldValue).or (whereOld.not.and newValue)).of_iff
  intro e
  change e 0 = hullStepValue square head witnesses sentinel (e 1) (e 2) ↔ _
  by_cases h : old (e 2) <;> unfold old at h <;> simp [hullStepValue, old, before, expanded, h]

noncomputable def hullStep (C square head witnesses sentinel previous : V) : V :=
  OpenTuring.SetTheory.Graphs.parameterGraph (hullStepValue square head witnesses sentinel)
    (hullStepValue_definable square head witnesses sentinel) C previous

theorem hullStep_definable (C square head witnesses sentinel : V) :
    ℒₛₑₜ-function₁[V] (hullStep C square head witnesses sentinel) := by
  letI := OpenTuring.SetTheory.Graphs.parameterGraph_definable (hullStepValue square head witnesses sentinel)
    (hullStepValue_definable square head witnesses sentinel)
  unfold hullStep
  definability

theorem hullStep_covers {C S square head witnesses sentinel other previous : V}
    (sentinelIn : sentinel ∈ C) (otherIn : other ∈ C) (distinct : other ≠ sentinel)
    (squareFn : square ∈ (C ×ˢ C) ^ C) (squareOnto : range square = C ×ˢ C)
    (headFn : head ∈ (C ×ˢ ((ω : V) ×ˢ tupleUniverse C)) ^ C)
    (headOnto : range head = C ×ˢ ((ω : V) ×ˢ tupleUniverse C))
    (witnessFn : witnesses ∈ S ^ (((S ^ C) ×ˢ (C ×ˢ ((ω : V) ×ˢ tupleUniverse C))) ×ˢ C))
    (previousFn : previous ∈ S ^ C) :
    let f := hullStep C square head witnesses sentinel previous
    f ∈ S ^ C ∧ range previous ⊆ range f ∧
      ∀ label ∈ (C ×ˢ ((ω : V) ×ˢ tupleUniverse C)), ∀ t ∈ C, ∀ y,
        (⟨(⟨(⟨previous, label⟩ₖ : V), t⟩ₖ : V), y⟩ₖ : V) ∈ witnesses → y ∈ range f := by
  let F := hullStepValue square head witnesses sentinel
  let defined := hullStepValue_definable square head witnesses sentinel
  letI := IsFunction.of_mem squareFn
  letI := IsFunction.of_mem previousFn
  letI := IsFunction.of_mem witnessFn
  letI := IsFunction.of_mem headFn
  have tagged {x a b : V} (entry : (⟨x, (⟨a, b⟩ₖ : V)⟩ₖ : V) ∈ square) :
      value square x = (⟨a, b⟩ₖ : V) := value_of_entry entry
  have old {x t y : V} (tag : (⟨x, (⟨sentinel, t⟩ₖ : V)⟩ₖ : V) ∈ square)
      (entry : (⟨t, y⟩ₖ : V) ∈ previous) : F previous x = y := by
    simp [F, hullStepValue, tagged tag, value_of_entry entry]
  have fresh {x a t r s label y : V} (notOld : a ≠ sentinel)
      (tag : (⟨x, (⟨a, t⟩ₖ : V)⟩ₖ : V) ∈ square)
      (index : (⟨t, (⟨r, s⟩ₖ : V)⟩ₖ : V) ∈ square)
      (named : (⟨r, label⟩ₖ : V) ∈ head)
      (hit : (⟨(⟨(⟨previous, label⟩ₖ : V), s⟩ₖ : V), y⟩ₖ : V) ∈ witnesses) :
      F previous x = y := by
    simp [F, hullStepValue, tagged tag, tagged index, notOld, value_of_entry named, value_of_entry hit]
  have pairIn {a b : V} (ha : a ∈ C) (hb : b ∈ C) : (⟨a, b⟩ₖ : V) ∈ C ×ˢ C :=
    mem_prod_iff.mpr ⟨a, ha, b, hb, rfl⟩
  have stays (x : V) (hx : x ∈ C) : F previous x ∈ S := by
    obtain ⟨p, inP, tag⟩ := exists_of_mem_function squareFn x hx
    obtain ⟨a, _, t, ht, rfl⟩ := mem_prod_iff.mp inP
    by_cases h : a = sentinel
    · subst a
      obtain ⟨y, inS, entry⟩ := exists_of_mem_function previousFn t ht
      exact (old tag entry).symm ▸ inS
    · obtain ⟨q, inQ, index⟩ := exists_of_mem_function squareFn t ht
      obtain ⟨r, hr, s, hs, rfl⟩ := mem_prod_iff.mp inQ
      obtain ⟨label, hl, named⟩ := exists_of_mem_function headFn r hr
      have dom : (⟨(⟨previous, label⟩ₖ : V), s⟩ₖ : V) ∈
          ((S ^ C) ×ˢ (C ×ˢ ((ω : V) ×ˢ tupleUniverse C))) ×ˢ C :=
        mem_prod_iff.mpr ⟨_, mem_prod_iff.mpr ⟨previous, previousFn, label, hl, rfl⟩, s, hs, rfl⟩
      obtain ⟨y, inS, hit⟩ := exists_of_mem_function witnessFn _ dom
      exact (fresh h tag index named hit).symm ▸ inS
  have output {x y : V} (hx : x ∈ C) (reads : F previous x = y) :
      y ∈ range (hullStep C square head witnesses sentinel previous) :=
    mem_range_of_kpair_mem ((OpenTuring.SetTheory.Graphs.parameterGraph_apply F defined C previous x y).mpr ⟨hx, reads.symm⟩)
  refine ⟨OpenTuring.SetTheory.Graphs.parameterGraph_function F defined _ _ _ stays, ?_, ?_⟩
  · intro y hy
    obtain ⟨t, entry⟩ := mem_range_iff.mp hy
    obtain ⟨x, tag⟩ := mem_range_iff.mp (squareOnto.symm ▸ pairIn sentinelIn (mem_of_mem_functions previousFn entry).1)
    exact output (mem_of_mem_functions squareFn tag).1 (old tag entry)
  · intro label hl s hs y hit
    obtain ⟨r, named⟩ := mem_range_iff.mp (headOnto.symm ▸ hl)
    obtain ⟨t, index⟩ := mem_range_iff.mp (squareOnto.symm ▸ pairIn (mem_of_mem_functions headFn named).1 hs)
    obtain ⟨x, tag⟩ := mem_range_iff.mp (squareOnto.symm ▸ pairIn otherIn (mem_of_mem_functions squareFn index).1)
    exact output (mem_of_mem_functions squareFn tag).1 (fresh distinct tag index named hit)

end OpenTuring.SetTheory.RelativeHierarchy
