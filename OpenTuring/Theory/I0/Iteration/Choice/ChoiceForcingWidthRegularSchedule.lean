module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingScheduleGrowth
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingWidthRegularFactor

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing.Iteration
open OpenTuring.Theory.I0.Iteration
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.OrdinalChoice
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [Countable V]
variable {seed w : V} {height : Ordinal V}
variable (h : History (finalCuts w) (priorWidths w) (priorCutoffs w) height.val)
local notation "C" => finalCuts w
local notation "S" => posets h.graph
local notation "O" => orders h.graph
local notation "P[" i "]" => limitPoset S C i
local notation "R[" i "]" => limitOrder S O C i
local notation "width" => priorWidths w
local notation "cutoff" => priorCutoffs w

/-- The earlier stages supply both parts of the limit-width requirement
once the extension factors through a tail closed at each requested
short length. The prefix chosen for that length is a successor stage. -/
theorem History.schedule_limit_width_of_closed_tails (i : Ordinal V) (hi : i < height)
    (seq : Seq w) (len : domain w = height.val)
    (rows : ∀ t ∈ height.val, value w t = scheduleStep seed (w ↾ t))
    (reads : ∀ t ∈ height.val, value width t = widthAt seed (priorCutoffs (w ↾ t)) t)
    (pos : ⊥ < i) (limit : OpenTuring.SetTheory.Rank.SuccClosed i)
    (positive : ∀ k ∈ i.val, (∅ : V) ∈ value width k)
    (prior : ∀ k ∈ i.val, Admissible (P[k]) (R[k]) (topThread k) (value width k) (value cutoff k) ∧
      ForcesShort (P[k]) (R[k]) (topThread k) (value width k))
    (full : OrderLaws (P[i.val]) (R[i.val]) (topThread i.val))
    (G : GroundGeneric (P[i.val]) (Refines (R[i.val])))
    (tail : ∀ (a j : Ordinal V) (hj : j < i), a.val ∈ value width j.val →
      ∃ (base : OrderLaws (P[j.val]) (R[j.val]) (topThread j.val))
        (H : GroundGeneric (P[j.val]) (Refines (R[j.val]))),
      letI := generic_extension_zf base.2.1 H base.1 base.2.2.1 base.2.2.2
      let f := checkEmbedding base.2.1 H base.1 base.2.2.1 base.2.2.2
      ∃ Q order one : GenericExtension base.2.1 H base.1, ∃ laws : OrderLaws Q order one,
        ∃ K : GroundGeneric Q (Refines order),
        ∃ e : GenericExtension laws.2.1 K laws.1 ≃ GenericExtension full.2.1 G full.1,
          (∀ x y, x ∈ y ↔ e x ∈ e y) ∧
          ClosedChoice.ClosedThrough Q order (f.map_ordinal a.val a.ordinal).toOrdinal ∧
          ∀ x : V, e (check laws.2.1 K laws.1 one (f.toEmbedding x)) =
            check full.2.1 G full.1 (topThread i.val) x) :
    letI := generic_extension_zf full.2.1 G full.1 full.2.2.1 full.2.2.2
    let g := check full.2.1 G full.1 (topThread i.val) (value width i.val)
    (∀ a ∈ g, HistoryChoice a) ∧ RegularLength g := by
  classical
  letI := generic_extension_zf full.2.1 G full.1 full.2.2.1 full.2.2.2
  let J := checkEmbedding full.2.1 G full.1 full.2.2.1 full.2.2.2
  have valid (t : V) (ht : t ∈ i.val) : Inaccessible (value cutoff t) ∧ value width t ∈ value cutoff t :=
    ⟨(prior t ht).1.1,(prior t ht).1.2.1⟩
  have grow := schedule_cutoffs_grow_below (seed := seed) height i seq len hi.le
    (fun t ht => ⟨(valid t ht).1.1,(reads t (hi.le t ht)) ▸ (valid t ht).2⟩)
  obtain ⟨γ,γsup,γpos,choose⟩ := schedule_limit_cutoff_supply height i seq len hi.le pos limit
    (fun t ht => (valid t ht).1) (fun t ht => (grow t ht).2)
  have supply (a : Ordinal V) (ha : a < γ) : ∃ ν : Ordinal V, a < ν ∧ ν < γ ∧ Inaccessible ν.val := by
    obtain ⟨k,kp,ak,kg,_⟩ := choose a ha
    have big := (valid k.val (i.ordinal.toIsTransitive.transitive _ kp _ k.lt_succ)).1
    exact ⟨big.1.toOrdinal,ak,kg,big⟩
  have nonempty : i.val ≠ ∅ := fun e => not_mem_empty (e ▸ (show (∅ : V) ∈ i.val from pos))
  have nonsucc : i.val ≠ SetTheory.succ (⋃ˢ i.val) := by
    intro e
    have last : ⋃ˢ i.val ∈ i.val := (congrArg (fun t : V => ⋃ˢ i.val ∈ t) e).mpr (mem_succ_self _)
    have bound : SetTheory.succ (⋃ˢ i.val) ∈ i.val := limit (i.ordinal.of_mem last).toOrdinal last
    rw [← e] at bound
    exact mem_irrefl i.val bound
  let θ := value width i.val
  have shape : θ = if Inaccessible γ.val then γ.val else successorCardinal γ.val := by
    change value width i.val = _
    rw [reads _ hi,widthAt,ite_eq_right nonempty,ite_eq_right nonsucc,← γsup]
  have policy : (Inaccessible γ.val ∧ θ = γ.val) ∨ (¬Inaccessible γ.val ∧ θ = successorCardinal γ.val) := by
    by_cases big : Inaccessible γ.val
    · exact .inl ⟨big,shape.trans (ite_eq_left big)⟩
    · exact .inr ⟨big,shape.trans (ite_eq_right big)⟩
  apply And.comm.mp
  refine limit_width_of_short_rows J γ θ γpos supply policy (fun a ha => ?_)
  let α := (γ.ordinal.of_mem ha).toOrdinal
  obtain ⟨k,kp,ak,_,μγ⟩ := choose α ha
  let j := k.succ
  have jHeight : j < height := kp.trans hi
  have read : value width j.val = value cutoff k.val :=
    (reads _ jHeight).trans ((widthAt_successor seed _ k).trans
      ((priorCutoffs_restriction seq len jHeight.le).1 _ k.lt_succ))
  have index : α.val ∈ value width j.val := read.symm ▸ ak
  obtain ⟨base,H,Q,order,one,laws,K,e,edges,closed,checks⟩ := tail α j kp index
  letI := generic_extension_zf base.2.1 H base.1 base.2.2.1 base.2.2.2
  let f := checkEmbedding base.2.1 H base.1 base.2.2.1 base.2.2.2
  have dc := (forcesShort_iff base.2.1 base.1 base.2.2.1 base.2.2.2 (value width j.val)).mp
    (prior j.val kp).2 H _ ((f.mem_iff _ _).mpr index)
  have jNext := limit j kp
  have small := h.schedule_initial_poset_small seq len rows reads j jHeight
    (fun t ht => valid t (i.ordinal.toIsTransitive.transitive _ jNext _ ht))
    (fun t ht => positive t (i.ordinal.toIsTransitive.transitive _ kp _ ht))
  have μbig := (valid j.val kp).1
  let μ := μbig.1.toOrdinal
  have bound := small_limit_prefix_bounds base H γ μ α θ μγ ha μbig small supply (policy.imp id And.right) dc
  have moved := factored_short_width laws K (f.map_ordinal α.val α.ordinal).toOrdinal (f.toEmbedding θ) dc closed bound e edges
  let x := e (check laws.2.1 K laws.1 one (f.toEmbedding a))
  let y := e (check laws.2.1 K laws.1 one (f.toEmbedding θ))
  change HistoryChoice x ∧ (∀ s ∈ y ^ x, ∃ b ∈ y, range s ⊆ b) at moved
  have checkX : x = J.toEmbedding a := checks a
  have checkY : y = J.toEmbedding θ := checks θ
  rwa [checkX,checkY] at moved

end OpenTuring.SetTheory.Forcing.Iteration
