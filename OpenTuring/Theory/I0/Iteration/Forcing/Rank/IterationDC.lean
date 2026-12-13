module
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.IterationClosure

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing.Iteration
open OpenTuring.Theory.I0.Iteration
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.OrdinalChoice
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [Countable V]
variable {cuts widths ranks : V} {height : Ordinal V}
variable (h : History cuts widths ranks height.val) (nonzero : (∅ : V) ∉ cuts)
variable (width : ∀ i ∈ height.val, (∅ : V) ∈ value widths i)
local notation "S" => posets h.graph
local notation "O" => orders h.graph
local notation "P[" i "]" => limitPoset S cuts i
local notation "R[" i "]" => limitOrder S O cuts i

omit [Countable V] in
private theorem closure_test (κ : Ordinal V) : ℒₛₑₜ-relation[V] (fun P o => ClosedChoice.ClosedThrough P o κ) := by
  let spec (P o : V) := ∀ p ∈ P, ∀ a : V, IsOrdinal a → a ⊆ κ.val → ∀ s ∈ P ^ a,
    (∀ i ∈ a, Refines o (value s i) p ∧ ∀ k ∈ i, Refines o (value s i) (value s k)) →
      ∃ q ∈ P, Refines o q p ∧ ∀ i ∈ a, Refines o q (value s i)
  have d : ℒₛₑₜ-relation[V] spec := by unfold spec Refines; definability
  exact d.of_iff fun v => ⟨fun h p hp a ord le => h p hp ord.toOrdinal le,
    fun h p hp a le => h p hp a.val a.ordinal le⟩

/-- Closure through a length below every width propagates over the
whole iteration. At a limit it follows by fusion, and at each earlier
stage closure itself supplies the DC used to bound coordinate unions. -/
theorem History.closed_through (κ : Ordinal V) (dc : HistoryChoice κ.val)
    (ordWidth : ∀ i ∈ height.val, IsOrdinal (value widths i))
    (cutBounds : ∀ c ∈ cuts, IsOrdinal c → c ⊆ height.val → κ.val ∈ c ∧ RegularLength c)
    (widthBounds : ∀ (i : Ordinal V) (hi : i < height),
      let law := h.order_laws nonzero width i (le_of_lt hi)
      ∀ H : GroundGeneric (P[i.val]) (Refines (R[i.val])),
        letI := generic_extension_zf law.2.1 H law.1 law.2.2.1 law.2.2.2
        let j := checkEmbedding law.2.1 H law.1 law.2.2.1 law.2.2.2
        let θ := (j.map_ordinal _ (ordWidth _ hi)).toOrdinal
        HistoryChoice (j.toEmbedding κ.val) → RegularLength θ.val ∧ j.toEmbedding κ.val ∈ θ.val) :
    ∀ b : Ordinal V, b ≤ height → ClosedChoice.ClosedThrough (P[b.val]) (R[b.val]) κ := by
  let good (i : V) := i ⊆ height.val → ClosedChoice.ClosedThrough (P[i]) (R[i]) κ
  have defined : ℒₛₑₜ-predicate[V] good := by
    have d := closure_test κ
    have dp : ℒₛₑₜ-function₁[V] (fun i => P[i]) :=
      DefinableFunction₃.comp (F := limitPoset) (hF := limitPoset_defines.to_definable)
        (DefinableFunction.const S) (DefinableFunction.const cuts) (DefinableFunction.projection 0)
    have dr : ℒₛₑₜ-function₁[V] (fun i => R[i]) := by
      let args : Fin 5 → (Fin 2 → V) → V := ![fun e => e 0,fun _ => S,fun _ => O,fun _ => cuts,fun e => e 1]
      exact Definable.substitution limitOrder_defines.to_definable (f := args) (by
        intro i; fin_cases i <;> first | exact DefinableFunction.projection 0 | exact DefinableFunction.projection 1 | exact DefinableFunction.const _)
    have sub : ℒₛₑₜ-predicate[V] (fun i => i ⊆ height.val) := by definability
    exact sub.imp (DefinableRel.comp (P := fun P o => ClosedChoice.ClosedThrough P o κ) (hP := d) dp dr)
  apply transfinite_induction good defined
  intro b earlier bh p hp α ak s sf chain
  have law := h.order_laws nonzero width b bh
  by_cases empty : α.val = ∅
  · exact ⟨p,hp,law.1 p hp,fun k hk => (not_mem_empty (empty ▸ hk)).elim⟩
  have room (i : Ordinal V) (ib : i < b) (_ : (⊥ : Ordinal V) ≤ i) :
      let l := h.order_laws nonzero width i (le_of_lt (lt_of_lt_of_le ib bh))
      ∀ H : GroundGeneric (P[i.val]) (Refines (R[i.val])),
        letI := generic_extension_zf l.2.1 H l.1 l.2.2.1 l.2.2.2
        let j := checkEmbedding l.2.1 H l.1 l.2.2.1 l.2.2.2
        AdmitsUnions (j.map_ordinal _ (ordWidth _ (lt_of_lt_of_le ib bh))).toOrdinal (j.map_ordinal α.val α.ordinal).toOrdinal := by
    have ih : i < height := lt_of_lt_of_le ib bh
    let l := h.order_laws nonzero width i ih.le
    dsimp only
    intro H
    letI := generic_extension_zf l.2.1 H l.1 l.2.2.1 l.2.2.2
    let j := checkEmbedding l.2.1 H l.1 l.2.2.1 l.2.2.2
    have old := closed_history_choice l.2.1 H l.1 l.2.2.1 l.2.2.2 κ dc (earlier i ib ih.le)
    obtain ⟨reg,before⟩ := widthBounds i ih H old
    let θ := (j.map_ordinal _ (ordWidth _ ih)).toOrdinal
    let μ := (j.map_ordinal κ.val κ.ordinal).toOrdinal
    have sub : (j.map_ordinal α.val α.ordinal).toOrdinal ≤ μ := j.map_subset ak
    have kPos : (∅ : V) ∈ value widths i.val := width _ ih
    have active : (0 : GenericExtension l.2.1 H l.1) ∈ θ.val := by
      have mapped := (j.mem_iff ∅ (value widths i.val)).mpr kPos
      rw [j.map_empty] at mapped
      rw [zero_def]
      change (∅ : GenericExtension l.2.1 H l.1) ∈ j.toEmbedding (value widths i.val)
      exact mapped
    exact ⟨reg,active,lt_of_le_of_lt sub (show μ < θ from before),old.mono sub⟩
  have bounds (c : V) (hc : c ∈ cuts) (ord : IsOrdinal c) (cb : c ⊆ b.val) (_ : ¬c ⊆ (∅ : V)) :=
    let l := cutBounds c hc ord (subset_trans cb bh)
    l.2 α.val (show α < ord.toOrdinal from lt_of_le_of_lt ak (show κ < ord.toOrdinal from l.1))
  obtain ⟨member,_,lower⟩ := h.fuse_over_prefix nonzero width (a := ⊥) bot_le bh (ne_empty_iff_isNonempty.mp empty)
    ordWidth room bounds hp sf (fun k _ => by simp) (fun k hk => (chain k hk).2)
  obtain ⟨k,hk⟩ := (ne_empty_iff_isNonempty.mp empty).nonempty
  exact ⟨_,member,law.2.1 _ member _ (mem_of_mem_functions sf (function_value_entry sf hk)).2 p hp (lower k hk) (chain k hk).1,lower⟩

end OpenTuring.SetTheory.Forcing.Iteration
