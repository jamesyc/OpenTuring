module
public import OpenTuring.SetTheory.Coding.DecodedElementarity
public import OpenTuring.SetTheory.Graphs.BoundedRelation
public import OpenTuring.Theory.I0.Iteration.Rank.PowerRestriction
public import OpenTuring.SetTheory.Rank.CodedFiniteFixes
public import OpenTuring.SetTheory.Rank.SuccessorClosure
public import OpenTuring.SetTheory.Rank.TaggingLogic
public import OpenTuring.SetTheory.Classes.Coded.SetOperations
public import Foundation.FirstOrder.SetTheory.Recursion.Seq
public import Foundation.FirstOrder.Syntax.Classical.BinderNotation
public import Foundation.FirstOrder.Syntax.Classical.Operator
public import Foundation.FirstOrder.Tarski.Definability
public import Foundation.FirstOrder.Tarski.Operator
public import Foundation.Logic.LogicSymbol
public import OpenTuring.FirstOrder.MembershipFragment
public import OpenTuring.Store
public import OpenTuring.SetTheory.Classes.UltrapowerSyntax
public import OpenTuring.SetTheory.Coding.CodedElementarity
public import OpenTuring.SetTheory.Rank.FoundationCollection
public import OpenTuring.SetTheory.Coding.FoundationOperations
public import OpenTuring.SetTheory.Classes.RelativeConstructibleSemantics
public import OpenTuring.SetTheory.Rank.FoundationSyntax
public import OpenTuring.SetTheory.Coding.SetAssignments
public import OpenTuring.Theory.I0.Iteration.Rank.RankCarrierMap
public import Mathlib.Order.Basic

public section

open OpenTuring.SetTheory.Classes (class_mem)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (TransitiveClass)
open OpenTuring.SetTheory.Graphs

open OpenTuring.SetTheory.Classes (basePoint class_zf)

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.AssignmentCode (At Domain)
open OpenTuring.FirstOrder.MembershipFragment (Formula)
open OpenTuring.SetTheory.Coding.SetAssignments (CodedElementary At_definable)
open OpenTuring.SetTheory.Coding.SetElementarity (domainMem elementary_preserves_subset)
open OpenTuring.SetTheory.Graphs (pair_components_in)
open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevel_defined cumulativeLevel_mono mem_cumulativeLevel)
open OpenTuring.FirstOrder.MembershipFragment (lower lower_eval rename rename_eval toFormula toFormula_eval)
open OpenTuring.SetTheory.RankStage OpenTuring.SetTheory.RelativeHierarchy OpenTuring.SetTheory.Graphs
open OpenTuring.SetTheory.Rank (level_in_level)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "E" => (fun (x y : V) => x ∈ y)
local notation "Point" => Domain E

attribute [local instance] stageSetStructure

private def graphEntry : Formula 3 :=
  .ex ((.mem 0 1 : Formula 4).conjunction (rename orderedPairFormula ![0, 2, 3]))

private def traceEdge : SetTheorySemisentence 3 := toFormula graphEntry

private theorem traceEdge_eval {D : V} (transitive : IsTransitive D) (g i a : Point D) :
    traceEdge.Evalb ![g, i, a] ↔ (⟨i.val, a.val⟩ₖ : V) ∈ g.val := by
  rw [traceEdge, toFormula_eval, graphEntry]
  have reads (p : Point D) :
      (rename orderedPairFormula (![0, 2, 3] : Fin 3 → Fin 4)).eval
        (fun x y : Point D => x ∈ y) (Fin.cases p ![g, i, a]) ↔
        p.val = (⟨i.val, a.val⟩ₖ : V) := by
    have args : Fin.cases p ![g, i, a] ∘ (![0, 2, 3] : Fin 3 → Fin 4) = ![p, i, a] := by
      rw [Matrix.fun_eq_vec_three (Fin.cases p ![g, i, a] ∘ (![0, 2, 3] : Fin 3 → Fin 4))]; rfl
    rw [rename_eval, args]
    exact orderedPairFormula_eval transitive p i a
  rw [Formula.eval]
  simp only [Formula.eval_conjunction, Formula.eval, reads]
  exact ⟨fun ⟨p, h, eq⟩ => eq ▸ (show p.val ∈ g.val from h),
    fun h => ⟨⟨_, transitive.transitive _ g.property _ h⟩, h, rfl⟩⟩

private theorem traceEdge_read {D : V} (transitive : IsTransitive D) (g i a : Point D) :
    traceEdge.Eval (g :> i :> fun _ : Fin 1 => a) Empty.elim ↔ (⟨i.val, a.val⟩ₖ : V) ∈ g.val := by
  simpa only [Matrix.vec_single_eq_const] using traceEdge_eval transitive g i a

def traceSentence : SetTheorySemisentence 3 :=
  “g h W. (∀ i ∈ h, ∃ a ∈ W, !traceEdge g i a) ∧
    (∀ i ∈ h, ∀ a ∈ W, !traceEdge g i a → ∀ z,
      z ∈ a ↔ ∃ k ∈ i, ∃ b ∈ W, !traceEdge g k b ∧ ∀ u ∈ z, u ∈ b)”

@[expose] def StageTrace (g h W : V) : Prop :=
  (∀ i ∈ h, ∃ a ∈ W, (⟨i, a⟩ₖ : V) ∈ g) ∧
    (∀ i ∈ h, ∀ a ∈ W, (⟨i, a⟩ₖ : V) ∈ g → ∀ z,
      z ∈ a ↔ ∃ k ∈ i, ∃ b ∈ W, (⟨k, b⟩ₖ : V) ∈ g ∧ z ⊆ b)

theorem trace_eval {D : V} (transitive : IsTransitive D) (g h W : Point D)
    (subsets : ∀ b ∈ W.val, ∀ z : V, z ⊆ b → z ∈ D) :
    (lower traceSentence id Empty.elim).eval (domainMem D) ![g, h, W] ↔ StageTrace g.val h.val W.val := by
  have read : (lower traceSentence id Empty.elim).eval (domainMem D) ![g, h, W] ↔
      traceSentence.Evalb ![g, h, W] := by
    simpa only [Semiformula.Evalb.eq_1, Function.comp_id, Empty.eq_elim, stage_mem] using
      lower_eval (V := Point D) traceSentence id Empty.elim ![g, h, W]
  rw [read]
  have eval : traceSentence.Evalb ![g, h, W] ↔
      (∀ i : Point D, i.val ∈ h.val → ∃ a : Point D, a.val ∈ W.val ∧ (⟨i.val, a.val⟩ₖ : V) ∈ g.val) ∧
      (∀ i : Point D, i.val ∈ h.val → ∀ a : Point D, a.val ∈ W.val → (⟨i.val, a.val⟩ₖ : V) ∈ g.val →
        ∀ z : Point D, z.val ∈ a.val ↔ ∃ k : Point D, k.val ∈ i.val ∧ ∃ b : Point D,
          b.val ∈ W.val ∧ (⟨k.val, b.val⟩ₖ : V) ∈ g.val ∧
            ∀ u : Point D, u.val ∈ z.val → u.val ∈ b.val) := by
    simp [traceSentence, traceEdge_eval transitive, -Subtype.forall, -Subtype.exists]; rfl
  rw [eval]
  let memberPoint (a : Point D) (x : V) (hx : x ∈ a.val) : Point D := ⟨x, transitive.transitive _ a.property _ hx⟩
  constructor
  · rintro ⟨total, recurrent⟩
    refine ⟨fun i hi => ?_, fun i hi a ha edge z => ?_⟩
    · obtain ⟨a, inside, pair⟩ := total (memberPoint h i hi) hi
      exact ⟨a.val, inside, pair⟩
    let ip := memberPoint h i hi
    let ap := memberPoint W a ha
    constructor
    · intro hz
      let zp := memberPoint ap z hz
      obtain ⟨k, hk, b, hb, atB, bound⟩ := (recurrent ip hi ap ha edge zp).mp hz
      exact ⟨k.val, hk, b.val, hb, atB, fun u hu => bound (memberPoint zp u hu) hu⟩
    · rintro ⟨k, hk, b, hb, atB, bound⟩
      exact (recurrent ip hi ap ha edge ⟨z, subsets b hb z bound⟩).mpr
        ⟨memberPoint ip k hk, hk, memberPoint W b hb, hb, atB, fun u => bound u.val⟩
  · rintro ⟨total, recurrent⟩
    refine ⟨fun i hi => ?_, fun i hi a ha edge z => ?_⟩
    · obtain ⟨a, ha, pair⟩ := total i.val hi
      exact ⟨memberPoint W a ha, ha, pair⟩
    have recurrence := recurrent i.val hi a.val ha edge z.val
    constructor
    · intro hz
      obtain ⟨k, hk, b, hb, atB, bound⟩ := recurrence.mp hz
      exact ⟨memberPoint i k hk, hk, memberPoint W b hb, hb, atB, fun u => bound u.val⟩
    · rintro ⟨k, hk, b, hb, atB, bound⟩
      exact recurrence.mpr ⟨k.val, hk, b.val, hb, atB, fun u hu => bound (memberPoint z u hu) hu⟩

theorem trace_correct (γ : Ordinal V) {g W : V} (trace : StageTrace g (γ : V) W) :
    ∀ i ∈ (γ : V), ∀ a ∈ W, (⟨i, a⟩ₖ : V) ∈ g → a = cumulativeLevel i := by
  let P (i : V) := i ∈ (γ : V) → ∀ a ∈ W, (⟨i, a⟩ₖ : V) ∈ g → a = cumulativeLevel i
  have defined : ℒₛₑₜ-predicate[V] P := by
    unfold P
    have h := cumulativeLevel_defined (V := V)
    definability
  have all : ∀ i : Ordinal V, P i := by
    apply transfinite_induction P defined
    intro i earlier hi a ha edge
    apply mem_ext_iff.mpr
    intro z
    rw [trace.2 i hi a ha edge z, mem_cumulativeLevel i]
    have below (k : V) (hk : k ∈ (i : V)) : k ∈ (γ : V) := γ.ordinal.toIsTransitive.transitive i.val hi k hk
    have correct (k : V) (hk : k ∈ (i : V)) (b : V) (hb : b ∈ W) (atB : (⟨k, b⟩ₖ : V) ∈ g) :
        b = cumulativeLevel k := earlier (IsOrdinal.of_mem hk).toOrdinal hk (below k hk) b hb atB
    constructor
    · rintro ⟨k, hk, b, hb, atB, bound⟩
      exact ⟨k, hk, correct k hk b hb atB ▸ bound⟩
    · rintro ⟨k, hk, bound⟩
      obtain ⟨b, hb, atB⟩ := trace.1 k (below k hk)
      exact ⟨k, hk, b, hb, atB, (correct k hk b hb atB).symm ▸ bound⟩
  intro i hi
  exact all (IsOrdinal.of_mem hi).toOrdinal hi

/-- Rank traces fit one successor above the limit rank. A coded map on
a transitive domain containing that rank preserves the lower levels. -/
theorem coded_map_preserves_levels (γ : Ordinal V) (closed : OpenTuring.SetTheory.Rank.SuccClosed γ)
    {D code : V} (coded : CodedElementary D code) (transitive : IsTransitive D)
    (contains : cumulativeLevel (γ.succ : V) ⊆ D)
    (heightIn : (γ : V) ∈ D) (heightAt : At E code (γ : V) (γ : V))
    (rankAt : At E code (cumulativeLevel (γ : V)) (cumulativeLevel (γ : V))) {i j : V}
    (hi : i ∈ (γ : V)) (hj : j ∈ (γ : V)) (edge : At E code i j) :
    At E code (cumulativeLevel i) (cumulativeLevel j) := by
  let W := cumulativeLevel (γ : V)
  let g := functionGraphOver (γ : V) cumulativeLevel cumulativeLevel_defined
  have spec (x y : V) : (⟨x, y⟩ₖ : V) ∈ g ↔ x ∈ (γ : V) ∧ y = cumulativeLevel x :=
    functionGraphOver_apply _ _ _ _ _
  have inside : g ∈ cumulativeLevel (γ.succ : V) := by
    rw [OpenTuring.SetTheory.Rank.level_succ, mem_power_iff]
    intro p hp
    obtain ⟨k, hk, rfl⟩ := (mem_functionGraphOver _ _ _ _).mp hp
    exact pair_at_limit γ closed (OpenTuring.SetTheory.Rank.ordinal_subset_level γ _ hk) (level_in_level γ hk)
  have trace : StageTrace g (γ : V) W := by
    refine ⟨fun k hk => ⟨_, level_in_level γ hk, (spec _ _).mpr ⟨hk, rfl⟩⟩, fun k hk a _ pair z => ?_⟩
    have membership : z ∈ cumulativeLevel k ↔ ∃ l ∈ k, z ⊆ cumulativeLevel l :=
      mem_cumulativeLevel (IsOrdinal.of_mem hk).toOrdinal
    rw [((spec _ _).mp pair).2, membership]
    have below (l : V) (hl : l ∈ k) := γ.ordinal.toIsTransitive.transitive k hk l hl
    exact ⟨fun ⟨l, hl, bound⟩ => ⟨l, hl, _, level_in_level γ (below l hl), (spec _ _).mpr ⟨below l hl, rfl⟩, bound⟩,
      fun ⟨l, hl, b, _, hb, bound⟩ => ⟨l, hl, ((spec l b).mp hb).2 ▸ bound⟩⟩
  obtain ⟨f, reads, elementary⟩ := coded.decoded_elementary
  let gp : Point D := ⟨g, contains _ inside⟩
  let hp : Point D := ⟨γ, heightIn⟩
  let wp : Point D := ⟨W, contains _ ((OpenTuring.SetTheory.Rank.level_succ γ).symm ▸ self_mem_power W)⟩
  have fixedHeight : f hp = hp := Subtype.ext ((reads.at_iff hp _).mp heightAt)
  have fixedLower : f wp = wp := Subtype.ext ((reads.at_iff wp _).mp rankAt)
  have subsets (b : V) (hb : b ∈ W) (z : V) (sub : z ⊆ b) : z ∈ D :=
    contains z ((OpenTuring.SetTheory.Rank.level_succ γ).symm ▸ mem_power_iff.mpr (subset_trans sub ((OpenTuring.SetTheory.Rank.level_transitive γ).transitive b hb)))
  let form := lower traceSentence id Empty.elim
  have after := (elementary form ![gp, hp, wp]).mp ((trace_eval transitive gp hp wp subsets).mpr trace)
  have args : f ∘ ![gp, hp, wp] = ![f gp, hp, wp] := by
    simp [Matrix.comp_vecCons', Matrix.vec_single_eq_const, Function.comp_def, fixedHeight, fixedLower]
  rw [args] at after
  have sound := trace_correct γ ((trace_eval transitive (f gp) hp wp subsets).mp after)
  have ipair := (spec i (cumulativeLevel i)).mpr ⟨hi, rfl⟩
  let p : Point D := ⟨_, transitive.transitive _ gp.property _ ipair⟩
  obtain ⟨inD, rankIn⟩ := pair_components_in transitive p.property
  let pi : Point D := ⟨i, inD⟩
  let vi : Point D := ⟨cumulativeLevel i, rankIn⟩
  have moved : (f pi).val = j := (reads.at_iff pi _).mp edge
  have valueIn : (f vi).val ∈ W := by
    have h := (elementary.mem_iff vi wp).mp (level_in_level γ hi)
    change (f vi).val ∈ (f wp).val at h
    rwa [fixedLower] at h
  have output := (elementary.mem_iff p gp).mp ipair
  change (f p).val ∈ (f gp).val at output
  rw [OpenTuring.SetTheory.Coding.SetElementarity.elementary_preserves_kpair transitive elementary
    (p := p) (x := pi) (y := vi) rfl, moved] at output
  exact (reads.at_iff vi _).mpr (sound j hj _ valueIn output)

theorem rank_graph_preserves_levels (γ : Ordinal V) (closed : OpenTuring.SetTheory.Rank.SuccClosed γ) {code : V}
    (coded : CodedElementary (cumulativeLevel (γ.succ.succ : V)) code) {i j : V}
    (hi : i ∈ (γ : V)) (hj : j ∈ (γ : V)) (edge : At E code i j) :
    At E code (cumulativeLevel i) (cumulativeLevel j) := by
  obtain ⟨heightIn, heightAt⟩ := rank_graph_fixes_height γ coded
  obtain ⟨f, reads, elementary⟩ := coded.decoded_elementary
  have lowerAt : At E code (cumulativeLevel (γ : V)) (cumulativeLevel (γ : V)) :=
    (reads.at_iff (rankLower γ) _).mpr (congrArg Subtype.val (rank_anchors_fixed γ elementary).2)
  have contains := cumulativeLevel_mono (le_of_lt γ.succ.lt_succ)
  exact coded_map_preserves_levels γ closed coded (OpenTuring.SetTheory.Rank.level_transitive γ.succ.succ)
    contains (contains _ heightIn) heightAt lowerAt hi hj edge

/-- Each lower-rank set lies in the image of a lower-rank level under
the proper map. This is the cofinality used to recover its carrier action. -/
theorem Witness.lower_map_cofinal {height κ W X U graph : V} (w : Witness height κ W X U graph)
    (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal) :
    ∀ b ∈ W, ∃ a ∈ W, ∃ c, At E graph a c ∧ b ∈ c := by
  let γ := w.heightOrdinal.toOrdinal
  letI := class_zf X
  let C := basePoint X
  let D := (℘ C).val
  have carrier : X = cumulativeLevel (γ.succ : V) := w.carrier
  have rank : W = cumulativeLevel (γ : V) := w.lowerLevel
  have cTrans : IsTransitive X := carrier.symm ▸ OpenTuring.SetTheory.Rank.level_transitive γ.succ
  have transitive : IsTransitive D := TransitiveClass.power_transitive C cTrans
  have sub : X ⊆ D := fun a ha => (TransitiveClass.power_mem_iff C a).mpr
    ⟨cTrans.transitive a ha, class_mem C.property ha⟩
  have cIn : X ∈ D := (TransitiveClass.power_mem_iff C X).mpr ⟨subset_refl X, C.property⟩
  have rankIn : W ∈ X := by rw [rank, carrier, OpenTuring.SetTheory.Rank.level_succ]; exact self_mem_power _
  have heightIn : height ∈ X := by
    rw [carrier, OpenTuring.SetTheory.Rank.level_succ]
    exact mem_power_iff.mpr (OpenTuring.SetTheory.Rank.ordinal_subset_level γ)
  obtain ⟨h, _, coded, entries, _⟩ := w.restricts_class_power
  obtain ⟨f, reads, elementary⟩ := coded.decoded_elementary
  let x : Point D := ⟨X, cIn⟩
  let lower : Point D := ⟨W, sub _ rankIn⟩
  have fixed : f x = x := Subtype.ext ((reads.at_iff x X).mp ((entries X cIn X).mpr w.fixesCarrier))
  have union : W = ⋃ˢ X := by rw [carrier, OpenTuring.SetTheory.Rank.level_succ, RelativeSetOperations.union_power]; exact rank
  have rankAt : At E h W W := by
    have moved := RelativeSetOperations.preserves_union transitive elementary (out := lower) (A := x) union
    rw [fixed] at moved
    exact (reads.at_iff lower W).mpr (moved.trans union.symm)
  have heightAt : At E h height height := (entries _ (sub _ heightIn) _).mpr w.fixesHeight
  intro b hb
  obtain ⟨β, before, bounded⟩ := (mem_cumulativeLevel γ).mp (rank ▸ hb)
  let β' := (IsOrdinal.of_mem before).toOrdinal
  let α := β'.succ
  have below : α < γ := closed β' before
  have bIn : b ∈ cumulativeLevel (α : V) := (mem_cumulativeLevel α).mpr ⟨β, mem_succ_self β, bounded⟩
  have αIn : (α : V) ∈ W := rank.symm ▸ OpenTuring.SetTheory.Rank.ordinal_subset_level γ _ below
  obtain ⟨j, jIn, entry⟩ := exists_of_mem_function w.restriction.1 α.val αIn
  have map := (w.restriction.map_iff αIn).mpr entry
  obtain ⟨j', _, jOrdinal, atJ, _, _, _⟩ := (stage_graphs X U).mp w.stages α α.ordinal
  have same : j' = j := (w.restriction.map_unique αIn).unique atJ map
  let ζ := (same ▸ jOrdinal : IsOrdinal j).toOrdinal
  have ζBelow : ζ < γ := (OpenTuring.SetTheory.Rank.ordinal_mem_level_iff ζ γ).mp (rank ▸ jIn)
  have loosen : α ≤ ζ := w.ordinal_le_image α ζ map
  have lowerIncluded : W ⊆ X := by
    intro a ha
    rw [carrier]
    exact cumulativeLevel_mono (le_of_lt γ.lt_succ) a (rank ▸ ha)
  have atα : At E h α.val j := (entries _ (sub _ (lowerIncluded _ αIn)) _).mpr map
  have stageImage := coded_map_preserves_levels γ closed coded transitive (carrier ▸ sub)
    (sub _ heightIn) heightAt (rank ▸ rankAt) below ζBelow atα
  have stageIn : cumulativeLevel (α : V) ∈ W := rank.symm ▸ level_in_level γ below
  have maps := (entries _ (sub _ (lowerIncluded _ stageIn)) _).mp stageImage
  exact ⟨_, stageIn, _, (w.codedRestriction.2 _ stageIn _).mpr maps, cumulativeLevel_mono loosen _ bIn⟩

private theorem fixes_subset_of_fixed_members {D code : V} (transitive : IsTransitive D)
    (coded : CodedElementary D code) (S p : Point D) (fixed : At E code S.val S.val)
    (all : ∀ z ∈ S.val, At E code z z) (bound : p.val ⊆ S.val) : At E code p.val p.val := by
  obtain ⟨f, reads, elementary⟩ := coded.decoded_elementary
  have image := (elementary_preserves_subset transitive elementary p S).mp bound
  change (f p).val ⊆ (f S).val at image
  rw [show f S = S from Subtype.ext ((reads.at_iff S _).mp fixed)] at image
  have agrees (z : V) (hz : z ∈ S.val) : z ∈ p.val ↔ z ∈ (f p).val := by
    let zp : Point D := ⟨z, transitive.transitive _ S.property z hz⟩
    have same : (f zp).val = z := (reads.at_iff zp z).mp (all z hz)
    have relation := elementary.mem_iff zp p
    change z ∈ p.val ↔ (f zp).val ∈ (f p).val at relation
    rwa [same] at relation
  exact (reads.at_iff p _).mpr (mem_ext_iff.mpr fun z =>
    ⟨fun hz => (agrees z (image z hz)).mpr hz, fun hz => (agrees z (bound z hz)).mp hz⟩)

/-- A coded rank map fixing the ordinals below a bound fixes every
element of that cumulative rank. The induction uses the graph as a set
parameter, so it also works for externally ill-founded models. -/
theorem rank_graph_fixes_below (γ : Ordinal V) (closed : OpenTuring.SetTheory.Rank.SuccClosed γ) {code : V}
    (coded : CodedElementary (cumulativeLevel (γ.succ.succ : V)) code) (bound : Ordinal V) (le : bound ≤ γ)
    (fixed : ∀ k ∈ (bound : V), At E code k k) : ∀ x ∈ cumulativeLevel (bound : V), At E code x x := by
  let D := cumulativeLevel (γ.succ.succ : V)
  have transitive : IsTransitive D := OpenTuring.SetTheory.Rank.level_transitive γ.succ.succ
  let P (i : V) := i ⊆ (bound : V) → ∀ x ∈ cumulativeLevel i, At E code x x
  have described : ℒₛₑₜ-predicate[V] P := by
    have levels := cumulativeLevel_defined (V := V)
    have edges := At_definable (V := V)
    unfold P
    definability
  have all : ∀ i : Ordinal V, P i := by
    apply transfinite_induction P described
    intro i ih ib x hx
    obtain ⟨k,hk,small⟩ := (mem_cumulativeLevel i).mp hx
    have before : k ∈ (bound : V) := ib k hk
    have kg : k ∈ (γ : V) := le k before
    have wide : cumulativeLevel (γ : V) ⊆ D := cumulativeLevel_mono (le_of_lt (γ.lt_succ.trans γ.succ.lt_succ))
    let S : Point D := ⟨cumulativeLevel k,wide _ (level_in_level γ kg)⟩
    let p : Point D := ⟨x,wide x (cumulativeLevel_mono (show i ≤ γ from le_trans (show i ≤ bound from ib) le) x hx)⟩
    exact fixes_subset_of_fixed_members transitive coded S p (rank_graph_preserves_levels γ closed coded kg kg (fixed k before))
      (ih (i.ordinal.of_mem hk).toOrdinal hk (bound.ordinal.toIsTransitive.transitive k before)) small
  exact all bound (subset_refl _)

/-- Fixing every ordinal below the limit would fix the entire domain.
The induction uses the coded embedding as a parameter of the ZF model. -/
theorem rank_graph_has_critical (γ : Ordinal V) (closed : OpenTuring.SetTheory.Rank.SuccClosed γ) {code : V}
    (coded : CodedElementary (cumulativeLevel (γ.succ.succ : V)) code)
    (moves : ∃ x ∈ cumulativeLevel (γ.succ.succ : V), ¬At E code x x) :
    ∃ κ : Ordinal V, κ < γ ∧ ¬At E code (κ : V) (κ : V) ∧ ∀ b ∈ (κ : V), At E code b b := by
  classical
  let D := cumulativeLevel (γ.succ.succ : V)
  let X := cumulativeLevel (γ.succ : V)
  let W := cumulativeLevel (γ : V)
  have transitive : IsTransitive D := OpenTuring.SetTheory.Rank.level_transitive γ.succ.succ
  obtain ⟨f, reads, elementary⟩ := coded.decoded_elementary
  let carrier := rankCarrier γ
  let lower := rankLower γ
  obtain ⟨fixCarrier, fixLower⟩ := rank_anchors_fixed γ elementary
  have existsMove : ∃ κ : Ordinal V, κ < γ ∧ ¬At E code (κ : V) (κ : V) := by
    by_contra none
    have fixedOrdinal (k : V) (hk : k ∈ (γ : V)) : At E code k k := by
      by_contra moved
      exact none ⟨(IsOrdinal.of_mem hk).toOrdinal, hk, moved⟩
    have allW := rank_graph_fixes_below γ closed coded γ le_rfl fixedOrdinal
    have allX (z : V) (hz : z ∈ X) : At E code z z :=
      fixes_subset_of_fixed_members transitive coded lower (rankElement γ z hz)
        ((reads.at_iff lower _).mpr (congrArg Subtype.val fixLower)) allW (mem_power_iff.mp (OpenTuring.SetTheory.Rank.level_succ γ ▸ hz))
    obtain ⟨z, hz, moved⟩ := moves
    exact moved (fixes_subset_of_fixed_members transitive coded carrier ⟨z, hz⟩
      ((reads.at_iff carrier _).mpr (congrArg Subtype.val fixCarrier)) allX (mem_power_iff.mp (OpenTuring.SetTheory.Rank.level_succ γ.succ ▸ hz)))
  let moved (a : V) := a ∈ (γ : V) ∧ ¬At E code a a
  have defined : ℒₛₑₜ-predicate[V] moved := by
    have edges := At_definable (V := V)
    unfold moved
    definability
  obtain ⟨κ, found, least⟩ := exists_minimal moved defined existsMove
  refine ⟨κ, found.1, found.2, fun b hb => ?_⟩
  by_contra changes
  have below := γ.ordinal.toIsTransitive.transitive κ.val found.1 b hb
  exact (not_le_of_gt (show (IsOrdinal.of_mem hb).toOrdinal < κ from hb))
    (least (IsOrdinal.of_mem hb).toOrdinal ⟨below, changes⟩)

set_option maxHeartbeats 800000 in
/-- A successor-closed ordinal has even finite tail zero. -/
theorem even_of_succ_closed (γ : Ordinal V) (closed : OpenTuring.SetTheory.Rank.SuccClosed γ) :
    OpenTuring.SetTheory.Rank.evenOrdinalDef.Evalb ![(γ : V)] := by
  have empty : Defined (fun x : Fin 1 → V => x 0 = ∅) isEmpty := by
    refine .mk fun x => ?_
    simpa [isEmpty, SetTheory.IsEmpty] using (isEmpty_iff_eq_empty (x := x 0))
  have equality {k : Nat} (v : Fin k → V) (a b : SetTheorySemiterm Empty k) :
      ((Semiformula.Operator.Eq.eq (L := ℒₛₑₜ)).operator ![a, b]).Eval v Empty.elim ↔
        a.val v Empty.elim = b.val v Empty.elim := by
    rw [Semiformula.eval_operator, Matrix.fun_eq_vec_two (Semiterm.val v Empty.elim ∘ ![a, b])]
    exact Tarski.Structure.Eq.eq (L := ℒₛₑₜ) _ _
  have reading : OpenTuring.SetTheory.Rank.evenOrdinalDef.Evalb ![(γ : V)] ↔
      IsOrdinal (γ : V) ∧ ∃ w n chain zero base : V, w = (ω : V) ∧ n ∈ w ∧ zero = ∅ ∧
        Seq chain ∧ lh chain = SetTheory.succ n ∧ base = znth chain zero ∧
        (γ : V) = znth chain n ∧ IsOrdinal base ∧ (∀ a ∈ base, ∃ b ∈ base, a ∈ b) ∧
        ∀ i ∈ n, ∃ a b : V, a = znth chain i ∧ b = znth chain (SetTheory.succ i) ∧
          b = SetTheory.succ (SetTheory.succ a) := by
    simp [OpenTuring.SetTheory.Rank.evenOrdinalDef, Semiformula.eval_nestFormulae, Semiformula.eval_nestFormulaeFunc, IsOrdinal.defined.iff,
      ω.defined.iff, empty.iff, seq.defined.iff, lh.defined.iff, succ.defined.iff, znth.defined.iff,
      Semiterm.val_bvar,
      LogicalConnective.HomClass.map_and, LogicalConnective.HomClass.map_imply,
      LogicalConnective.Prop.arrow_eq, Matrix.vecForall_iff, Matrix.vec_single_eq_const,
      Function.comp_def, Fin.forall_fin_succ, eq_comm]
    intro _
    constructor
    · rintro ⟨n, hn, trace, seq, length, ends, ord, limit, moves⟩
      exact ⟨n, hn, trace, seq, length, ends, ord, limit, fun i hi => moves i hi _ _ _ rfl rfl rfl⟩
    · rintro ⟨n, hn, trace, seq, length, ends, ord, limit, moves⟩
      refine ⟨n, hn, trace, seq, length, ends, ord, limit, fun i hi a b j atA atB atJ => ?_⟩
      subst a
      subst b
      subst j
      exact moves i hi
  let chain : V := !⟦(γ : V)⟧
  have seq : Seq chain := singleton_seq _
  have value : (γ : V) = znth chain (∅ : V) :=
    (seq.znth_eq_of_mem ((mem_singleton_seq_iff _ _).mpr rfl)).symm
  refine reading.mpr ⟨γ.ordinal, ω, ∅, chain, ∅, (γ : V), rfl, empty_mem_ω, rfl, seq, ?_,
    value, value, γ.ordinal, ?_, fun i hi => (not_mem_empty hi).elim⟩
  · simp [chain]
  · intro a ha
    let α := (IsOrdinal.of_mem ha).toOrdinal
    exact ⟨α.succ, closed α ha, mem_succ_self a⟩

end OpenTuring.Theory.I0.Iteration
