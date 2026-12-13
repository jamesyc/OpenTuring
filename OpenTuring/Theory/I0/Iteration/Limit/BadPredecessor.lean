module
public import OpenTuring.Theory.I0.Iteration.Limit.BadHullLevels

public section

open OpenTuring.SetTheory.Classes (RelativeConstructible class_mem relativeConstructibleStage stage_in_class)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.RelativeHierarchy

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A bad value has a bad member at a common later time. The accompanying
set trace gives the exact images of the original value up to that time. -/
theorem Witness.bad_predecessor_at_later_time {height κ W X U graph history square n x : V}
    (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal)
    (clock : CarrierRangeClock X) (pairs : square ∈ (X ×ˢ X) ^ X) (onto : range square = X ×ˢ X)
    (states : ∀ i ∈ (ω : V), IterationState height W X (znth history i))
    (hn : n ∈ (ω : V)) (known : RelativeConstructible X x) (bad : BadAt X history (⟨n,x⟩ₖ : V)) :
    ∃ m ∈ (ω : V), n ⊆ m ∧ ∃ f y, znth f n = x ∧ y ∈ znth f m ∧ RelativeConstructible X y ∧
      BadAt X history (⟨m,y⟩ₖ : V) ∧ (∀ k ∈ (ω : V), RelativeConstructible X (znth f k)) ∧
      ∀ k ∈ (ω : V), n ⊆ k → MapAt X (kpair.π₁ (znth history k)) (znth f k) (znth f (SetTheory.succ k)) := by
  let pair : V := ⟨n,x⟩ₖ
  obtain ⟨p,root,A,hp,nodes,desc⟩ := bad
  obtain ⟨q,hq,edge⟩ := desc p hp
  have qNode := nodes q hq
  have atQ := w.ambient_limit_reads_self closed clock pairs onto states qNode
  have initialEdge := (w.ambient_membership_respects_agreement closed clock pairs onto states atQ.2 root.2).mpr edge
  have both (r : V) (hr : r ∈ ({q,pair} : V)) : AmbientNode X r := by
    rcases mem_insert.mp hr with rfl | h
    · exact qNode.1
    · exact (mem_singleton_iff.mp h).symm ▸ ambient_pair_node hn known
  obtain ⟨β, bound, maps, system, reads, _⟩ := w.ambient_stage_diagram_covers closed clock pairs onto states both
  let S := relativeConstructibleStage X β.val
  have qIn := bound q (mem_insert.mpr (.inl rfl))
  have pairIn := bound pair (mem_insert.mpr (.inr (mem_singleton_iff.mpr rfl)))
  obtain ⟨m,hm,qBefore,startBefore,g,f,gRun,fRun,member⟩ :=
    (w.ambient_compare_iff_stage closed clock pairs onto states β reads qIn pairIn).mp initialEdge
  have run : CarrierRun S maps n x f := by simpa only [pair,kpair.π₁_kpair,kpair.π₂_kpair] using fRun
  let y := znth g m
  have later : (⟨m,y⟩ₖ : V) ∈ CarrierPairs S := mem_prod_iff.mpr ⟨m,hm,y,gRun.value_mem hm,rfl⟩
  have same := system.agrees_with_run gRun hm qBefore
  have eq := (w.ambient_compare_iff_stage closed clock pairs onto states β (R := Eq) reads qIn later).mpr same
  refine ⟨m,hm,by simpa only [pair,kpair.π₁_kpair] using startBefore,f,y,run.at_start hn,member,
    class_mem (stage_in_class X β) (gRun.value_mem hm),⟨q,⟨qNode,ambient_agrees_symm eq⟩,A,hq,nodes,desc⟩,
    fun k hk => class_mem (stage_in_class X β) (run.value_mem hk),?_⟩
  intro k hk active
  have restriction := reads k hk
  letI := IsFunction.of_mem restriction.1
  obtain ⟨v,_,entry⟩ := exists_of_mem_function restriction.1 (znth f k) (run.value_mem hk)
  rw [run.after k hk active, OpenTuring.SetTheory.Graphs.value_of_entry entry]
  exact (restriction.map_iff (run.value_mem hk)).mpr entry

end OpenTuring.Theory.I0.Iteration
