module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingAdmissibleCutoff
public import OpenTuring.Theory.I0.WitnessAscent
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.WoodinHistory

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing.Iteration
open OpenTuring.Theory.I0.Iteration
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs RankGround OpenTuring.Theory.I0.Iteration OpenTuring.SetTheory.OrdinalChoice
attribute [local instance] OpenTuring.Theory.I0.Iteration.stageSetStructure
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem zero_conditions (S cuts : V) (nonzero : (∅ : V) ∉ cuts) : limitPoset S cuts ∅ = ({∅} : V) := by
  apply mem_ext_iff.mpr
  intro p
  rw [mem_limit,mem_singleton_iff]
  constructor
  · intro h
    have empty := subset_prod_of_mem_function h.function
    exact subset_empty_iff_eq_empty.mp (by simpa only [empty_prod] using empty)
  · rintro rfl
    refine ⟨inferInstance,domain_empty,fun i hi => (not_mem_empty hi).elim,fun c hc _ small => ?_⟩
    exact (nonzero (subset_empty_iff_eq_empty.mp small ▸ hc)).elim

private def regularDef : SetTheorySemisentence 1 :=
  “γ. ∀ a ∈ γ, ∀ f, !OpenTuring.SetTheory.Graphs.functionGraph f γ a → ∃ b ∈ γ, ∃ r, !range.dfn r f ∧ !isSubsetOf r b”

private theorem regular_defines : ℒₛₑₜ-predicate[V] RegularLength via regularDef := .mk fun v => by
  simp [regularDef,RegularLength,OpenTuring.SetTheory.Graphs.functionGraph_defines.iff,range.defined.iff,Subset.defined_isSubsetOf.iff,
    Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

private theorem singleton_extension_iso {P o one : V} (only : P = ({one} : V)) (laws : OrderLaws P o one)
    (G : GroundGeneric P (Refines o)) :
    letI := generic_extension_zf laws.2.1 G laws.1 laws.2.2.1 laws.2.2.2
    ∃ e : V ≃ GenericExtension laws.2.1 G laws.1,
      (∀ x y, x ∈ y ↔ e x ∈ e y) ∧ ∀ x, e x = check laws.2.1 G laws.1 one x := by
  letI := generic_extension_zf laws.2.1 G laws.1 laws.2.2.1 laws.2.2.2
  let j := checkEmbedding laws.2.1 G laws.1 laws.2.2.1 laws.2.2.2
  have full (p : V) : G.holds p ↔ p ∈ P := by
    refine ⟨G.condition _,fun hp => ?_⟩
    obtain ⟨q,hq⟩ := G.inhabited
    have same : p = one := mem_singleton_iff.mp (only ▸ hp)
    exact same.symm ▸ G.weakens hq laws.2.2.1 (laws.2.2.2 q (G.condition _ hq))
  have filter (z : GenericExtension laws.2.1 G laws.1) :
      z ∈ j.toEmbedding P ↔ ∃ p, G.holds p ∧ z = j.toEmbedding p :=
    (j.mem_image_iff z P).trans (exists_congr fun p => and_congr_left fun _ => (full p).symm)
  have onto (z : GenericExtension laws.2.1 G laws.1) : ∃ p, j.toEmbedding p = z := by
    obtain ⟨x,rfl⟩ := (genericNameModel laws.2.1 G laws.1).onto z
    exact ⟨nameValue P x,(j.map_nameValue P x).trans (nameValue_generic laws.2.1 G laws.1 laws.2.2.1 laws.2.2.2 filter x)⟩
  let e := Equiv.ofBijective j.toEmbedding ⟨j.toEmbedding.injective,onto⟩
  exact ⟨e,fun x y => (j.mem_iff x y).symm,fun _ => rfl⟩

private theorem regular_in_singleton_extension {P o one γ : V} (only : P = ({one} : V)) (laws : OrderLaws P o one)
    (G : GroundGeneric P (Refines o)) (reg : RegularLength γ) :
    letI := generic_extension_zf laws.2.1 G laws.1 laws.2.2.1 laws.2.2.2
    RegularLength (check laws.2.1 G laws.1 one γ) := by
  letI := generic_extension_zf laws.2.1 G laws.1 laws.2.2.1 laws.2.2.2
  obtain ⟨e,edges,checks⟩ := singleton_extension_iso only laws G
  have moved := OpenTuring.FirstOrder.MembershipFragment.equiv_realize e edges regularDef ![γ]
  have env : e ∘ ![γ] = ![check laws.2.1 G laws.1 one γ] := by
    funext i
    exact Fin.cases (checks γ) (fun j => j.elim0) i
  rw [env] at moved
  exact (regular_defines.iff _).mp (moved.mp ((regular_defines.iff ![γ]).mpr reg))

private theorem short_in_singleton_extension {P o one γ : V} (only : P = ({one} : V)) (laws : OrderLaws P o one)
    (G : GroundGeneric P (Refines o)) (dc : ∀ t ∈ γ, HistoryChoice t) :
    letI := generic_extension_zf laws.2.1 G laws.1 laws.2.2.1 laws.2.2.2
    ∀ t ∈ check laws.2.1 G laws.1 one γ, HistoryChoice t := by
  letI := generic_extension_zf laws.2.1 G laws.1 laws.2.2.1 laws.2.2.2
  obtain ⟨e,edges,checks⟩ := singleton_extension_iso only laws G
  have moved := OpenTuring.FirstOrder.MembershipFragment.Formula.eval_equiv e (· ∈ ·) (· ∈ ·) edges shortChoiceExpr ![γ]
  have env : e ∘ ![γ] = ![check laws.2.1 G laws.1 one γ] := by
    funext i
    exact Fin.cases (checks γ) (fun j => j.elim0) i
  rw [env] at moved
  exact (shortChoice_eval _).mp (moved.mp ((shortChoice_eval γ).mpr dc))

theorem schedule_width_ordinal_and_naturals {seed w : V} (height i : Ordinal V)
    (hi : i < height) (seq : Seq w) (len : domain w = height.val)
    (initial : IsOrdinal seed) (nat : (ω : V) ⊆ seed)
    (earlier : ∀ k ∈ i.val, Inaccessible (value (priorCutoffs w) k)) :
    IsOrdinal (widthAt seed (priorCutoffs (w ↾ i.val)) i.val) ∧
      (ω : V) ⊆ widthAt seed (priorCutoffs (w ↾ i.val)) i.val := by
  classical
  have old := priorCutoffs_restriction seq len (height.ordinal.toIsTransitive.transitive i.val hi)
  by_cases z : i.val = ∅
  · simpa only [widthAt,ite_eq_left z] using And.intro initial nat
  by_cases last : i.val = succ (⋃ˢ i.val)
  · have inside : ⋃ˢ i.val ∈ i.val := (congrArg (fun a : V => ⋃ˢ i.val ∈ a) last).mpr (mem_succ_self _)
    have big := earlier _ inside
    rw [widthAt,ite_eq_right z,ite_eq_left last,old.1 _ inside]
    exact ⟨big.1,big.1.toIsTransitive.transitive _ big.2.1⟩
  let sup := ⋃ˢ range (priorCutoffs (w ↾ i.val))
  have ordinal : IsOrdinal sup := IsOrdinal.sUnion fun r hr => by
    obtain ⟨k,hk,rfl⟩ := (old.2 r).mp hr
    exact (earlier k hk).1
  have zero : (0 : V) ∈ i.val := IsOrdinal.empty_mem_iff_nonempty.mpr (ne_empty_iff_isNonempty.mp z)
  have ωsub : (ω : V) ⊆ sup := fun n hn => mem_sUnion_iff.mpr ⟨_,(old.2 _).mpr ⟨0,zero,rfl⟩,
    (earlier 0 zero).1.toIsTransitive.transitive _ (earlier 0 zero).2.1 _ hn⟩
  unfold widthAt
  rw [ite_eq_right z,ite_eq_right last]
  change IsOrdinal (if Inaccessible sup then sup else successorCardinal sup) ∧
    (ω : V) ⊆ (if Inaccessible sup then sup else successorCardinal sup)
  split_ifs
  · exact ⟨ordinal,ωsub⟩
  · have next := successorCardinal_spec sup
    exact ⟨next.1,subset_trans ωsub (next.1.toIsTransitive.transitive _ (ordinal_lt_successorCardinal ordinal.toOrdinal))⟩

private def regularExpr := OpenTuring.FirstOrder.MembershipFragment.lower regularDef id Empty.elim

def ForcesRegular (Q o one γ : V) : Prop :=
  ∀ p ∈ Q, ForcesBelow Q o p regularExpr ![checkName one γ]

private theorem forcesRegular_defined : ℒₛₑₜ-relation₄[V] ForcesRegular := by
  let force := forcesBelowDef regularExpr
  let test : SetTheorySemisentence 4 :=
    “Q o one γ. ∃ t, !checksDef one γ t ∧ ∀ p ∈ Q, !force Q o p t”
  have read : Defined (fun v : Fin 4 → V => ForcesBelow (v 0) (v 1) (v 2) regularExpr ![v 3]) force := by
    refine .mk fun v => ?_
    have eq : (fun i : Fin 1 => v i.succ.succ.succ) = ![v 3] := by
      funext i
      exact Fin.cases rfl (fun j => j.elim0) i
    exact eq ▸ (forcesBelow_defines (V := V) regularExpr).iff v
  exact (show Defined (fun v : Fin 4 → V => ForcesRegular (v 0) (v 1) (v 2) (v 3)) test from
    .mk fun v => by simp [test,ForcesRegular,checks_defines.iff,← checkName_iff,read.iff,
      Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]).to_definable

theorem forcesRegular_iff [Countable V] {Q o one : V} (laws : OrderLaws Q o one) (γ : V) :
    ForcesRegular Q o one γ ↔ ∀ H : GroundGeneric Q (Refines o),
      letI := generic_extension_zf laws.2.1 H laws.1 laws.2.2.1 laws.2.2.2
      RegularLength (check laws.2.1 H laws.1 one γ) := by
  have test (H : GroundGeneric Q (Refines o)) :
      letI := generic_extension_zf laws.2.1 H laws.1 laws.2.2.1 laws.2.2.2
      regularExpr.eval (quotientMembership laws.2.1 H laws.1)
        (Quotient.mk (nameSetoid laws.2.1 H laws.1) ∘ ![checkName one γ]) ↔
        RegularLength (check laws.2.1 H laws.1 one γ) := by
    letI := generic_extension_zf laws.2.1 H laws.1 laws.2.2.1 laws.2.2.2
    let g := check laws.2.1 H laws.1 one γ
    have vector : Quotient.mk (nameSetoid laws.2.1 H laws.1) ∘ ![checkName one γ] = ![g] := by
      funext i
      exact Fin.cases rfl (fun j => j.elim0) i
    rw [vector]
    have read : regularExpr.eval (· ∈ ·) ![g] ↔ regularDef.Evalb ![g] := by
      simpa only [regularExpr,Semiformula.Evalb.eq_1,Function.comp_id,Empty.eq_elim] using
        OpenTuring.FirstOrder.MembershipFragment.lower_eval regularDef id Empty.elim ![g]
    exact read.trans (regular_defines.iff ![g])
  constructor
  · intro all H
    obtain ⟨p,hp⟩ := H.inhabited
    exact (test H).mp ((below_iff_every_generic laws.2.1 laws.1 (H.condition _ hp) _ _).mp (all p (H.condition _ hp)) H hp)
  · intro all p hp
    exact (below_iff_every_generic laws.2.1 laws.1 hp _ _).mpr fun H _ => (test H).mpr (all H)

private theorem stage_good_defined (len S O cuts widths ranks : V) :
    ℒₛₑₜ-predicate[V] (fun t => t ∈ len → value ranks t ≠ ∅ ∧
      ForcesShort (limitPoset S cuts t) (limitOrder S O cuts t) (topThread t) (value widths t) ∧
      ForcesRegular (limitPoset S cuts t) (limitOrder S O cuts t) (topThread t) (value widths t)) := by
  letI : ℒₛₑₜ-function₃[V] limitPoset := limitPoset_defines.to_definable
  letI : ℒₛₑₜ-function₄[V] limitOrder := limitOrder_defines.to_definable
  let args : Fin 4 → (Fin 1 → V) → V :=
    ![(fun e => limitPoset S cuts (e 0)),(fun e => limitOrder S O cuts (e 0)),
      (fun e => topThread (e 0)),(fun e => value widths (e 0))]
  have params (i : Fin 4) : (ℒₛₑₜ).DefinableFunction (args i) := by
    have cases : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    rcases cases i with rfl | rfl | rfl | rfl <;> dsimp [args]
    · definability
    · exact DefinableFunction₄.comp (F := limitOrder) (DefinableFunction.const S)
        (DefinableFunction.const O) (DefinableFunction.const cuts) (DefinableFunction.projection 0)
    · unfold topThread
      definability
    · definability
  have short := Definable.substitution (f := args) (forcesShort_defines (V := V)).to_definable params
  have reg := Definable.substitution (f := args) (forcesRegular_defined (V := V)) params
  exact Definable.imp (by definability) (Definable.and (by definability) (Definable.and short reg))

/-- Reduce totality of the least-cutoff schedule to regularity in the
actual stage generics along with DC below the width. The induction
passes all three verified facts at earlier stages to the next step. -/
theorem rank_schedule_total_of_stages [Countable V] (height : Ordinal V) {κ s : V} {j : V → V}
    (elem : OpenTuring.FirstOrder.MembershipFragment.Elementary (· ∈ ·) j) (orbit : ClassOrbit height.val κ s j) (seq : Seq s)
    (closed : OpenTuring.SetTheory.Rank.SuccClosed height)
    [Nonempty (Points height)] [(Points height)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (seed : Ordinal (Points height)) (nat : (ω : Points height) ⊆ seed.val) (seedRegular : RegularLength seed.val)
    (seedShort : ∀ t ∈ seed.val, HistoryChoice t) (len : Ordinal (Points height))
    (regular : ∀ {w : Points height} (seqW : Seq w) (dom : domain w = len.val) (rows : ∀ t ∈ len.val, value w t = scheduleStep seed.val (w ↾ t))
      (a : Ordinal (Points height)) (ha : a < len) (positive : a.val ≠ ∅)
      (h : History (finalCuts w) (priorWidths w) (priorCutoffs w) len.val)
      (graph : h.graph = posets w)
      (readWidth : ∀ t ∈ len.val, value (priorWidths w) t = widthAt seed.val (priorCutoffs (w ↾ t)) t),
      let Q := fun i => limitPoset (posets h.graph) (finalCuts w) i
      let R := fun i => limitOrder (posets h.graph) (orders h.graph) (finalCuts w) i
      (∀ t ∈ a.val, (ω : Points height) ⊆ value (priorWidths w) t) →
      (∀ t ∈ a.val, Admissible (Q t) (R t) (topThread t) (value (priorWidths w) t) (value (priorCutoffs w) t) ∧
        ForcesShort (Q t) (R t) (topThread t) (value (priorWidths w) t) ∧
        ForcesRegular (Q t) (R t) (topThread t) (value (priorWidths w) t)) →
      ∀ (laws : OrderLaws (Q a.val) (R a.val) (topThread a.val)) (H : GroundGeneric (Q a.val) (Refines (R a.val))),
        letI := generic_extension_zf laws.2.1 H laws.1 laws.2.2.1 laws.2.2.2
        let g := check laws.2.1 H laws.1 (topThread a.val) (value (priorWidths w) a.val)
        (∀ t ∈ g, HistoryChoice t) ∧ RegularLength g) :
    ∃ w : Points height, Seq w ∧ domain w = len.val ∧
      (∀ t ∈ len.val, value w t = scheduleStep seed.val (w ↾ t)) ∧
      ∃ h : History (finalCuts w) (priorWidths w) (priorCutoffs w) len.val,
        h.graph = posets w ∧ ∀ t ∈ len.val,
          let Q := limitPoset (posets h.graph) (finalCuts w) t
          let R := limitOrder (posets h.graph) (orders h.graph) (finalCuts w) t
          let γ := value (priorWidths w) t
          let δ := value (priorCutoffs w) t
          γ = widthAt seed.val (priorCutoffs (w ↾ t)) t ∧ Admissible Q R (topThread t) γ δ ∧
            ForcesShort Q R (topThread t) γ ∧ ForcesRegular Q R (topThread t) γ := by
  obtain ⟨w,seqW,dom,rows⟩ := woodin_schedule seed.val len
  obtain ⟨h,graph,read⟩ := woodin_history_of_rows len seqW dom rows
  let Q := fun i => limitPoset (posets h.graph) (finalCuts w) i
  let R := fun i => limitOrder (posets h.graph) (orders h.graph) (finalCuts w) i
  have readCut (t : Points height) (ht : t ∈ len.val) :
      value (priorCutoffs w) t = nextCutoff (Q t) (R t) (topThread t) (value (priorWidths w) t) :=
    (read t ht).2
  let short (t : Points height) := ForcesShort (Q t) (R t) (topThread t) (value (priorWidths w) t)
  let reg (t : Points height) := ForcesRegular (Q t) (R t) (topThread t) (value (priorWidths w) t)
  let good (t : Points height) := t ∈ len.val → value (priorCutoffs w) t ≠ ∅ ∧ short t ∧ reg t
  have defGood : ℒₛₑₜ-predicate[Points height] good :=
    stage_good_defined len.val (posets h.graph) (orders h.graph) (finalCuts w) (priorWidths w) (priorCutoffs w)
  have zero := zero_not_finalCuts (seed := seed.val) (w := w) (fun t ht => rows t (dom ▸ ht))
  have all : ∀ a : Ordinal (Points height), good a.val := by
    apply transfinite_induction good defGood
    intro a ih ha
    have prev (t : Points height) (ht : t ∈ a.val) :
        Admissible (Q t) (R t) (topThread t) (value (priorWidths w) t) (value (priorCutoffs w) t) ∧
          short t ∧ reg t := by
      have small := len.ordinal.toIsTransitive.transitive _ ha _ ht
      have active : good t := ih (a.ordinal.of_mem ht).toOrdinal ht
      obtain ⟨nz,dc,regular⟩ := active small
      refine ⟨?_,dc,regular⟩
      rw [readCut t small] at nz ⊢
      exact ((nextCutoff_spec (Q t) (R t) (topThread t) (value (priorWidths w) t)).2 nz).1
    have width (t : Ordinal (Points height)) (ht : t ≤ a) :
        IsOrdinal (value (priorWidths w) t.val) ∧ (ω : Points height) ⊆ value (priorWidths w) t.val := by
      have tl : t < len := lt_of_le_of_lt ht ha
      rw [(read t.val tl).1]
      exact schedule_width_ordinal_and_naturals len t tl seqW dom seed.ordinal nat fun i hi => (prev i (ht i hi)).1.1
    have laws := h.order_laws_below (height := len) zero a (le_of_lt ha) fun t ht =>
      (width (a.ordinal.of_mem ht).toOrdinal (le_of_lt (show _ < a from ht))).2 _ (by simp)
    let γ := (width a le_rfl).1.toOrdinal
    have stage (H : GroundGeneric (Q a.val) (Refines (R a.val))) :
        letI := generic_extension_zf laws.2.1 H laws.1 laws.2.2.1 laws.2.2.2
        let g := check laws.2.1 H laws.1 (topThread a.val) γ.val
        (∀ t ∈ g, HistoryChoice t) ∧ RegularLength g := by
      by_cases az : a.val = ∅
      · have single : Q a.val = ({topThread a.val} : Points height) := by
          rw [az]
          simpa only [Q,topThread,empty_prod] using zero_conditions (posets h.graph) (finalCuts w) zero
        have initial : γ.val = seed.val := by
          change value (priorWidths w) a.val = seed.val
          simpa only [widthAt,ite_eq_left az] using (read a.val ha).1
        exact ⟨short_in_singleton_extension single laws H (initial.symm ▸ seedShort),
          regular_in_singleton_extension single laws H (initial.symm ▸ seedRegular)⟩
      · exact regular seqW dom rows a ha az h graph (fun t ht => (read t ht).1)
          (fun t ht => (width (a.ordinal.of_mem ht).toOrdinal (le_of_lt (show _ < a from ht))).2) prev laws H
    obtain ⟨δ,ok⟩ := admissible_rank_cutoff height elem orbit seq closed γ laws (width a le_rfl).2
      (fun H _ => (stage H).2)
    change value (priorCutoffs w) a.val ≠ ∅ ∧ short a.val ∧ reg a.val
    refine ⟨?_,(forcesShort_iff laws.2.1 laws.1 laws.2.2.1 laws.2.2.2 γ.val).mpr (fun H => (stage H).1),
      (forcesRegular_iff laws γ.val).mpr (fun H => (stage H).2)⟩
    rw [readCut _ ha]
    exact (nextCutoff_spec (Q a.val) (R a.val) (topThread a.val) γ.val).1.mpr ⟨δ.val,ok⟩
  refine ⟨w,seqW,dom,rows,h,graph,fun t ht => ?_⟩
  have active : good t := all (len.ordinal.of_mem ht).toOrdinal
  obtain ⟨nz,dc,reg'⟩ := active ht
  refine ⟨(read t ht).1,?_,dc,reg'⟩
  rw [readCut _ ht] at nz ⊢
  exact ((nextCutoff_spec (Q t) (R t) (topThread t) (value (priorWidths w) t)).2 nz).1

/-- Admissibility supplies short DC in the flat successor extension
via the order isomorphism with the two-step presentation. -/
theorem History.successor_short_of_admissible [Countable V] {cuts widths ranks : V} {height : Ordinal V}
    (h : History cuts widths ranks height.val) (nonzero : (∅ : V) ∉ cuts)
    (i : Ordinal V) (fits : i.succ ≤ height) (cut : i.succ.val ∉ cuts)
    (positive : ∀ k ∈ i.succ.val, (∅ : V) ∈ value widths k) :
    let Q := fun t => limitPoset (posets h.graph) cuts t
    let R := fun t => limitOrder (posets h.graph) (orders h.graph) cuts t
    let γ := value widths i.val
    let δ := value ranks i.val
    Admissible (Q i.val) (R i.val) (topThread i.val) γ δ →
    ForcesShort (Q i.val) (R i.val) (topThread i.val) γ →
    ForcesShort (Q i.succ.val) (R i.succ.val) (topThread i.succ.val) δ := by
  let S := posets h.graph
  let O := orders h.graph
  let Q := fun t => limitPoset S cuts t
  let R := fun t => limitOrder S O cuts t
  let γ := value widths i.val
  let δ := value ranks i.val
  let A := rankLevyName (Q i.val) (R i.val) (topThread i.val) γ δ
  dsimp only
  intro adm short
  have before := lt_of_lt_of_le i.lt_succ fits
  let early : ∀ k ∈ i.val, (∅ : V) ∈ value widths k := fun k hk => positive k (i.lt_succ.le k hk)
  let base := h.order_laws_below nonzero i (le_of_lt before) early
  let full := h.order_laws_below nonzero i.succ fits positive
  have law := levy_successor_stage base.2.1 base.1 base.2.2.1 base.2.2.2 γ δ (positive _ i.lt_succ)
  have row : OrderLaws (successorPoset (Q i.val) (R i.val) A) (successorOrder (Q i.val) (R i.val) A)
      (⟨topThread i.val,∅⟩ₖ : V) := ⟨law.1,law.2.1,law.2.2.1,law.2.2.2.1⟩
  apply (forcesShort_iff full.2.1 full.1 full.2.2.1 full.2.2.2 δ).mpr
  intro G
  have ps : value S i.val = successorPoset (Q i.val) (R i.val) A := by
    rw [h.poset_at before]; simp only [stageAt,kpair.π₁_kpair]; rfl
  have os : value O i.val = successorOrder (Q i.val) (R i.val) A := by
    rw [h.order_at before]; simp only [stageAt,kpair.π₂_kpair]; rfl
  obtain ⟨f,fn,_,onto,_,reflects⟩ := h.successor_iso_below nonzero i before cut early
  rw [ps] at fn onto
  rw [os] at reflects
  obtain ⟨J,_,e,edges,checks⟩ := orderIso_extensions G fn reflects full.2.1 full.1 full.2.2.1 full.2.2.2
    row.2.1 row.1 row.2.2.1 row.2.2.2 onto
  letI := generic_extension_zf full.2.1 G full.1 full.2.2.1 full.2.2.2
  letI := generic_extension_zf row.2.1 J row.1 row.2.2.1 row.2.2.2
  have after := (forcesShort_iff row.2.1 row.1 row.2.2.1 row.2.2.2 δ).mp (adm.2.2 short) J
  apply (short_equiv e edges _).mpr
  rw [checks]
  exact after

end OpenTuring.SetTheory.Forcing.Iteration
