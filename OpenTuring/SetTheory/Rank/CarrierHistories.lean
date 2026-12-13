module
public import OpenTuring.SetTheory.Classes.Coded.BoundedPreimage
public import OpenTuring.SetTheory.Rank.SuccessorClosure
public import OpenTuring.SetTheory.Classes.Coded.SetOperations

public section

open OpenTuring.SetTheory.Classes (RelativeConstructible class_mem)

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.SetTheory.Recursion

open OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (TransitiveClass)
open OpenTuring.SetTheory.Graphs

open OpenTuring.SetTheory.Classes (ConstructiblePoint)

namespace OpenTuring.SetTheory.RelativeHierarchy

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory

open OpenTuring.SetTheory.Rank (cumulativeLevel)
open OpenTuring.SetTheory.Coding.SetAssignments (at_iff_mem_kpair)
open OpenTuring.SetTheory.RankStage
open OpenTuring.SetTheory.Graphs (functionGraphOver mem_functionGraphOver functionGraphOver_apply functionGraphOver_function)
open OpenTuring.SetTheory.Graphs (historySpace mem_historySpace boundedRelationGraph boundedRelationGraph_reads mem_boundedRelationGraph)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private def DecodesHistory (lower C code n f : V) : Prop :=
  f ∈ C ^ n ∧ ∀ i ∈ n, (⟨i, boundedPreimage lower code ({i} : V)⟩ₖ : V) ∈ f

private def decodesHistoryDef : SetTheorySemisentence 5 :=
  “low C code n f. ∃ fs, !function.dfn fs C n ∧ f ∈ fs ∧ ∀ i ∈ n, ∃ one row edge,
    !singleton.dfn one i ∧ !boundedPreimageDef row low code one ∧ !kpair.dfn edge i row ∧ edge ∈ f”

private theorem decodesHistory_defines : Defined (fun v : Fin 5 → V =>
    DecodesHistory (v 0) (v 1) (v 2) (v 3) (v 4)) decodesHistoryDef :=
  .mk fun v => by simp [decodesHistoryDef, DecodesHistory, function.defined.iff, singleton.defined.iff,
    boundedPreimage_defines.iff, kpair.defined.iff, Matrix.comp_vecCons', Function.comp_def,
    Matrix.vec_single_eq_const]

/-- The enumeration of histories is specified by its carrier, lower
rank, and ordinal index set. -/
def HistoryDecoderChart (lower C height g : V) : Prop :=
  ∀ p, p ∈ g ↔ ∃ code ∈ C, ∃ n ∈ height, ∃ f,
    p = (⟨(⟨code,n⟩ₖ : V),f⟩ₖ : V) ∧ DecodesHistory lower C code n f

def historyDecoderChartDef : SetTheorySemisentence 4 :=
  “low C height g. ∀ p, p ∈ g ↔ ∃ code ∈ C, ∃ n ∈ height, ∃ f inPair,
    !kpair.dfn inPair code n ∧ !kpair.dfn p inPair f ∧ !decodesHistoryDef low C code n f”

theorem historyDecoderChart_defines :
    ℒₛₑₜ-relation₄[V] HistoryDecoderChart via historyDecoderChartDef :=
  .mk fun v => by simp [historyDecoderChartDef, HistoryDecoderChart, kpair.defined.iff,
    decodesHistory_defines.iff, Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

theorem historyDecoderChart_unique {lower C height f g : V}
    (first : HistoryDecoderChart lower C height f) (second : HistoryDecoderChart lower C height g) : f = g :=
  mem_ext_iff.mpr fun p => (first p).trans (second p).symm

@[expose] noncomputable def membershipTable (W f : V) : V :=
  sep W (fun p : V => ∃ i w z : V, (⟨i, z⟩ₖ : V) ∈ f ∧ w ∈ z ∧ p = (⟨w, i⟩ₖ : V)) (by definability)

private theorem mem_membershipTable (W f p : V) : p ∈ membershipTable W f ↔
    p ∈ W ∧ ∃ i w z : V, (⟨i, z⟩ₖ : V) ∈ f ∧ w ∈ z ∧ p = (⟨w, i⟩ₖ : V) := mem_sep_iff

theorem membershipTable_subset (W f : V) : membershipTable W f ⊆ W :=
  fun p hp => ((mem_membershipTable W f p).mp hp).1

theorem decode_row (γ : Ordinal V) (closed : OpenTuring.SetTheory.Rank.SuccClosed γ) {A f : V}
    (indices : A ⊆ cumulativeLevel (γ : V)) (function : f ∈ cumulativeLevel (γ.succ : V) ^ A)
    {i z : V} (value : (⟨i, z⟩ₖ : V) ∈ f) :
    (boundedPreimage (cumulativeLevel (γ : V)) (membershipTable (cumulativeLevel (γ : V)) f) ({i} : V) : V) = z := by
  letI : IsFunction f := IsFunction.of_mem function
  obtain ⟨hi, hz⟩ := mem_of_mem_functions function value
  have zBound := mem_power_iff.mp (OpenTuring.SetTheory.Rank.level_succ γ ▸ hz)
  apply mem_ext_iff.mpr
  intro w
  simp only [mem_boundedPreimage_at, mem_singleton_iff, exists_eq_left, at_iff_mem_kpair, mem_membershipTable]
  constructor
  · rintro ⟨_, _, j, w', y, edge, member, eq⟩
    obtain ⟨wp, same⟩ := kpair_inj eq
    subst j
    exact wp.symm ▸ (IsFunction.unique edge value) ▸ member
  · intro member
    have wW := zBound w member
    exact ⟨wW, pair_at_limit γ closed wW (indices i hi), i, w, z, value, member, rfl⟩

variable {base : V} [(ConstructiblePoint base)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "Point" => ConstructiblePoint base

/-- A sequence of carrier elements indexed inside the lower rank belongs
to the constructible class. Its membership table is a subset of the lower
rank, and the class decodes each value using a bounded inverse image. -/
theorem carrier_histories_in_class (γ : Ordinal V) (closed : OpenTuring.SetTheory.Rank.SuccClosed γ) {A f : V}
    (carrier : RelativeConstructible base (cumulativeLevel (γ.succ : V))) (indices : A ⊆ cumulativeLevel (γ : V))
    (function : f ∈ cumulativeLevel (γ.succ : V) ^ A) : RelativeConstructible base f := by
  let W := cumulativeLevel (γ : V)
  let X := cumulativeLevel (γ.succ : V)
  have powX : X = ℘ W := OpenTuring.SetTheory.Rank.level_succ γ
  let members : V := membershipTable W f
  have insideX (S : V) (included : S ⊆ W) : RelativeConstructible base S := by
    have member : S ∈ X := powX.symm ▸ mem_power_iff.mpr included
    exact class_mem carrier member
  let domain : Point := ⟨A, insideX A indices⟩
  let lower : Point := ⟨W, insideX W (subset_refl W)⟩
  let code : Point := ⟨members, insideX members (membershipTable_subset W f)⟩
  let read (i : Point) := boundedPreimage lower code ({i} : Point)
  have reads : ℒₛₑₜ-function₁ read := by unfold read; definability
  let g := functionGraphOver domain read reads
  have decodes {i y : V} (hi : i ∈ A) (value : (⟨i, y⟩ₖ : V) ∈ f) :
      (read ⟨i, class_mem domain.property hi⟩).val = y := by
    unfold read
    rw [class_preimage_val, TransitiveClass.singleton_val]
    exact decode_row γ closed indices function value
  have same : g.val = f := by
    apply mem_ext_iff.mpr
    intro p
    constructor
    · intro hp
      let q : Point := ⟨p, class_mem g.property hp⟩
      obtain ⟨i, hi, shape⟩ := (mem_functionGraphOver domain read reads q).mp hp
      obtain ⟨y, _, edge⟩ := exists_of_mem_function function i.val hi
      have equal := (congrArg Subtype.val shape).trans (class_kpair_val i (read i))
      rw [decodes hi edge] at equal
      change p = (⟨i.val, y⟩ₖ : V) at equal
      exact equal.symm ▸ edge
    · intro present
      obtain ⟨i, hi, y, hy, rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function function p present)
      let index : Point := ⟨i, class_mem domain.property hi⟩
      let val : Point := ⟨y, class_mem carrier hy⟩
      have eq : val = read index := Subtype.ext (decodes hi present).symm
      exact (class_entry_iff g index val).mp ((functionGraphOver_apply domain read reads index val).mpr ⟨hi, eq⟩)
  exact same ▸ g.property

/-- The carrier and an index set enumerate the internal history space
of carrier-valued functions. The enumeration lives in the same class. -/
theorem carrier_enumerates_histories_decoding (γ : Ordinal V) (closed : OpenTuring.SetTheory.Rank.SuccClosed γ)
    (carrier : RelativeConstructible base (cumulativeLevel (γ.succ : V))) (height : Point)
    (indices : ∀ n ∈ height, n.val ⊆ cumulativeLevel (γ : V)) :
    let X : Point := ⟨cumulativeLevel (γ.succ : V), carrier⟩
    ∃ g ∈ (historySpace height X) ^ (X ×ˢ height), range g = historySpace height X ∧ HistoryDecoderChart (⋃ˢ X) X height g := by
  let X : Point := ⟨cumulativeLevel (γ.succ : V), carrier⟩
  let W := cumulativeLevel (γ : V)
  have power : X.val = ℘ W := OpenTuring.SetTheory.Rank.level_succ γ
  have lowerInside : W ∈ X.val := power.symm ▸ self_mem_power W
  let lower : Point := ⟨W, class_mem carrier lowerInside⟩
  let reads (code i : Point) := boundedPreimage lower code ({i} : Point)
  have function (code : Point) : ℒₛₑₜ-function₁ (reads code) := by unfold reads; definability
  have bounded (code i : Point) : reads code i ∈ X := by
    change (reads code i).val ∈ X.val
    change (boundedPreimage lower code ({i} : Point)).val ∈ X.val
    rw [power, class_preimage_val, mem_power_iff]
    exact fun _ h => (mem_boundedPreimage_at.mp h).1
  let Decodes (code n f : Point) := f ∈ X ^ n ∧ ∀ i ∈ n, (⟨i, reads code i⟩ₖ : Point) ∈ f
  have readDef : ℒₛₑₜ-function₂ reads := by unfold reads; definability
  have decoderDef : ℒₛₑₜ-relation₃ Decodes := by
    have into : (ℒₛₑₜ).Definable (fun e : Fin 3 → Point => e 2 ∈ X ^ e 1) := by definability
    have edge : (ℒₛₑₜ).Definable (fun e : Fin 4 → Point => (⟨e 0, reads (e 1) (e 0)⟩ₖ : Point) ∈ e 3) := by
      letI := readDef
      definability
    have inDomain : (ℒₛₑₜ).Definable (fun e : Fin 4 → Point => e 0 ∈ e 2) := by definability
    exact into.and (Definable.all (R := fun e i => i ∈ e 1 → (⟨i, reads (e 0) i⟩ₖ : Point) ∈ e 2)
      (inDomain.imp edge))
  have unique (code n : Point) : ∃! f, Decodes code n f := by
    let f := functionGraphOver n (reads code) (function code)
    have valid : f ∈ X ^ n := functionGraphOver_function n X _ _ (fun i _ => bounded code i)
    have paths (i : Point) (inside : i ∈ n) : (⟨i, reads code i⟩ₖ : Point) ∈ f :=
      (functionGraphOver_apply n (reads code) (function code) i _).mpr ⟨inside, rfl⟩
    refine ⟨f, ⟨valid, paths⟩, fun s decoded => ?_⟩
    have included (f s : Point) (one : Decodes code n f) (two : Decodes code n s) : f ⊆ s := by
      intro q hq
      obtain ⟨i, hi, y, _, rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function one.1 q hq)
      have eq := (exists_unique_of_mem_function one.1 i hi).unique hq (one.2 i hi)
      exact eq.symm ▸ two.2 i hi
    exact subset_antisymm (included s f decoded ⟨valid, paths⟩) (included f s ⟨valid, paths⟩ decoded)
  let S := historySpace height X
  let E (a f : Point) := ∃ c ∈ X, ∃ n ∈ height, a = (⟨c, n⟩ₖ : Point) ∧ Decodes c n f
  have relation : ℒₛₑₜ-relation E := by
    let step (e : Fin 3 → Point) (n : Point) :=
      e 0 ∈ X ∧ n ∈ height ∧ e 1 = (⟨e 0, n⟩ₖ : Point) ∧ Decodes (e 0) n (e 2)
    have inner : (ℒₛₑₜ).Definable (fun e : Fin 3 → Point => ∃ n, step e n) := by
      apply Definable.exs (R := step)
      have points : (ℒₛₑₜ).Definable (fun e : Fin 4 → Point => e 1 ∈ X ∧ e 0 ∈ height) := by definability
      have pair : (ℒₛₑₜ).Definable (fun e : Fin 4 → Point => e 2 = (⟨e 1, e 0⟩ₖ : Point)) := by definability
      exact (points.and (pair.and (decoderDef.retraction ![1, 0, 3]))).of_iff fun _ => and_assoc.symm
    have both := Definable.exs (R := fun e c => ∃ n, step (c :> e) n) inner
    exact both.of_iff fun e =>
      ⟨fun ⟨c, hc, n, hn, shape, reads⟩ => ⟨c, n, hc, hn, shape, reads⟩,
        fun ⟨c, n, hc, hn, shape, reads⟩ => ⟨c, hc, n, hn, shape, reads⟩⟩
  let g := boundedRelationGraph (X ×ˢ height) S E relation
  have atGraph (a f : Point) : (⟨a, f⟩ₖ : Point) ∈ g ↔ a ∈ X ×ˢ height ∧ f ∈ S ∧ E a f := by
    exact boundedRelationGraph_reads
  have functionG : g ∈ S ^ (X ×ˢ height) := by
    apply mem_function.intro (fun _ h => (mem_boundedRelationGraph.mp h).1)
    intro a ha
    obtain ⟨c, hc, n, hn, rfl⟩ := mem_prod_iff.mp ha
    obtain ⟨f, decoded, only⟩ := unique c n
    refine ⟨f, (atGraph _ f).mpr ⟨ha, mem_historySpace.mpr ⟨n, hn, decoded.1⟩, c, hc, n, hn, rfl, decoded⟩,
      fun p hp => ?_⟩
    obtain ⟨c', _, n', _, eq, valid⟩ := ((atGraph _ p).mp hp).2.2
    obtain ⟨sameC, sameN⟩ := kpair_inj eq
    subst c'
    subst n'
    exact only p valid
  refine ⟨g, functionG, mem_ext_iff.mpr (fun f => ?_), ?_⟩
  · constructor
    · intro found
      obtain ⟨a, pair⟩ := mem_range_iff.mp found
      exact ((atGraph a f).mp pair).2.1
    · intro inS
      obtain ⟨n, hn, valid⟩ := mem_historySpace.mp inS
      let table := membershipTable W f.val
      have tableIn : table ∈ X.val := power.symm ▸ mem_power_iff.mpr (membershipTable_subset W f.val)
      let code : Point := ⟨table, class_mem carrier tableIn⟩
      have hit : Decodes code n f := by
        refine ⟨valid, fun i hi => ?_⟩
        obtain ⟨y, _, pair⟩ := exists_of_mem_function valid i hi
        have value : (reads code i).val = y.val := by
          change (boundedPreimage lower code ({i} : Point)).val = y.val
          rw [class_preimage_val, TransitiveClass.singleton_val]
          exact decode_row γ closed (indices n hn) ((class_function_iff f n X).mp valid) ((class_entry_iff f i y).mp pair)
        exact (Subtype.ext value).symm ▸ pair
      have input : (⟨code, n⟩ₖ : Point) ∈ X ×ˢ height := mem_prod_iff.mpr ⟨code, tableIn, n, hn, rfl⟩
      exact mem_range_of_kpair_mem ((atGraph _ f).mpr ⟨input, inS, code, tableIn, n, hn, rfl, hit⟩)
  · have lowerRead : (⋃ˢ X) = lower := by
      apply Subtype.ext
      rw [TransitiveClass.sUnion_val]
      change ⋃ˢ X.val = W
      rw [power, RelativeSetOperations.union_power]
    rw [lowerRead]
    intro p
    constructor
    · intro inside
      obtain ⟨a, _, f, _, rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function functionG p inside)
      obtain ⟨c, hc, n, hn, rfl, hit⟩ := ((atGraph a f).mp inside).2.2
      exact ⟨c, hc, n, hn, f, rfl, hit⟩
    · rintro ⟨c, hc, n, hn, f, rfl, hit⟩
      exact (atGraph (⟨c,n⟩ₖ : Point) f).mpr ⟨mem_prod_iff.mpr ⟨c, hc, n, hn, rfl⟩,
        mem_historySpace.mpr ⟨n, hn, hit.1⟩, c, hc, n, hn, rfl, hit⟩

theorem carrier_enumerates_histories (γ : Ordinal V) (closed : OpenTuring.SetTheory.Rank.SuccClosed γ)
    (carrier : RelativeConstructible base (cumulativeLevel (γ.succ : V))) (height : Point)
    (indices : ∀ n ∈ height, n.val ⊆ cumulativeLevel (γ : V)) :
    let X : Point := ⟨cumulativeLevel (γ.succ : V), carrier⟩
    ∃ g ∈ (historySpace height X) ^ (X ×ˢ height), range g = historySpace height X := by
  obtain ⟨g, fn, onto, _⟩ := carrier_enumerates_histories_decoding γ closed carrier height indices
  exact ⟨g, fn, onto⟩

theorem carrier_enumerates_finite_sequences (γ : Ordinal V) (closed : OpenTuring.SetTheory.Rank.SuccClosed γ)
    (naturals : (ω : V) ⊆ cumulativeLevel (γ : V))
    (carrier : RelativeConstructible base (cumulativeLevel (γ.succ : V))) :
    let X : Point := ⟨cumulativeLevel (γ.succ : V), carrier⟩
    ∃ g ∈ historySpace (ω : Point) X ^ (X ×ˢ (ω : Point)), range g = historySpace (ω : Point) X := by
  apply carrier_enumerates_histories γ closed carrier (ω : Point)
  intro n hn
  have inOmega : n.val ∈ (ω : V) := by simpa only [(TransitiveClass.omega_val TransitiveClass.ContainsOmega.omega_mem)] using (show n.val ∈ (ω : Point).val from hn)
  exact subset_trans ((show IsOrdinal (ω : V) from inferInstance).toIsTransitive.transitive _ inOmega) naturals

theorem carrier_enumerates_finite_sequences_decoding (γ : Ordinal V) (closed : OpenTuring.SetTheory.Rank.SuccClosed γ)
    (naturals : (ω : V) ⊆ cumulativeLevel (γ : V))
    (carrier : RelativeConstructible base (cumulativeLevel (γ.succ : V))) :
    let X : Point := ⟨cumulativeLevel (γ.succ : V), carrier⟩
    ∃ g ∈ historySpace (ω : Point) X ^ (X ×ˢ (ω : Point)),
      range g = historySpace (ω : Point) X ∧ HistoryDecoderChart (⋃ˢ X) X (ω : Point) g := by
  apply carrier_enumerates_histories_decoding γ closed carrier (ω : Point)
  intro n hn
  have inOmega : n.val ∈ (ω : V) := by simpa only [(TransitiveClass.omega_val TransitiveClass.ContainsOmega.omega_mem)] using (show n.val ∈ (ω : Point).val from hn)
  exact subset_trans ((show IsOrdinal (ω : V) from inferInstance).toIsTransitive.transitive _ inOmega) naturals

end OpenTuring.SetTheory.RelativeHierarchy
