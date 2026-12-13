module
public import OpenTuring.Theory.I0.Iteration.Limit.AmbientBadTail

public section

open OpenTuring.SetTheory.Classes (relativeConstructibleStage)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.OmegaInterpretation (add zero_add add_succ succ_add add_mem_omega)
open OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.RelativeHierarchy

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem tailEntry_definable (h : V) : ℒₛₑₜ-function₂[V] (fun n i => znth h (add n i)) := by definability

@[expose] noncomputable def finiteTail (h n : V) : V :=
  parameterGraph (fun n i => znth h (add n i)) (tailEntry_definable h) (ω : V) n

theorem finiteTail_definable (h : V) : ℒₛₑₜ-function₁[V] (finiteTail h) := by
  letI := parameterGraph_definable (fun n i => znth h (add n i)) (tailEntry_definable h)
  exact DefinableFunction₂.comp (F := parameterGraph (fun n i => znth h (add n i)) (tailEntry_definable h))
    (DefinableFunction.const (ω : V)) (DefinableFunction.projection 0)

theorem finiteTail_at (h n : V) {i : V} (hi : i ∈ (ω : V)) : znth (finiteTail h n) i = znth h (add n i) := by
  let g := finiteTail h n
  have read (k : V) (hk : k ∈ (ω : V)) : (⟨k,znth h (add n k)⟩ₖ : V) ∈ g :=
    (parameterGraph_apply _ (tailEntry_definable h) _ n k _).mpr ⟨hk,rfl⟩
  have fn : g ∈ range g ^ (ω : V) := parameterGraph_function _ (tailEntry_definable h) _ _ n
    (fun k hk => mem_range_of_kpair_mem (read k hk))
  have dom := domain_eq_of_mem_function fn
  have seq : Seq g := ⟨IsFunction.of_mem fn,ω,dom,inferInstance⟩
  exact seq.znth_eq_of_mem (read i hi)

theorem finiteTail_shift (h n : V) {i : V} (hi : i ∈ (ω : V)) :
    znth (finiteTail h (SetTheory.succ n)) i = znth (finiteTail h n) (SetTheory.succ i) := by
  rw [finiteTail_at _ _ hi, finiteTail_at _ _ (ω_succ_closed hi), succ_add n i hi, add_succ n i hi]

/-- The exact successor equation holds throughout every internal finite tail. -/
theorem finiteTail_steps {height W X h n : V} (hn : n ∈ (ω : V))
    (each : ∀ i ∈ (ω : V), IterationState height W X (znth h i) ∧ Advances X (znth h i) (znth h (SetTheory.succ i))) :
    ∀ i ∈ (ω : V), IterationState height W X (znth (finiteTail h n) i) ∧
      Advances X (znth (finiteTail h n) i) (znth (finiteTail h n) (SetTheory.succ i)) := by
  intro i hi
  rw [finiteTail_at _ _ hi, finiteTail_at _ _ (ω_succ_closed hi), add_succ n i hi]
  exact each _ (add_mem_omega _ _ hn hi)

/-- Badness at an arbitrary internal time is badness at time zero of
the corresponding tail. The reduction takes place on one fixed stage. -/
theorem Witness.bad_at_finite_tail {height κ W X U graph history square n x : V}
    (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal)
    (clock : CarrierRangeClock X) (pairs : square ∈ (X ×ˢ X) ^ X) (onto : range square = X ×ˢ X)
    (states : ∀ i ∈ (ω : V), IterationState height W X (znth history i))
    (hn : n ∈ (ω : V)) (hx : OpenTuring.SetTheory.Classes.RelativeConstructible X x) :
    BadAt X (finiteTail history n) (⟨(0 : V),x⟩ₖ : V) ↔ BadAt X history (⟨n,x⟩ₖ : V) := by
  let p : V := ⟨n,x⟩ₖ
  have node : AmbientNode X p := ambient_pair_node hn hx
  obtain ⟨β, bound, maps, system, reads, fixed⟩ := w.ambient_stage_diagram_covers closed clock pairs onto states
    (A := ({p} : V)) (fun z hz => (mem_singleton_iff.mp hz).symm ▸ node)
  let S := relativeConstructibleStage X β.val
  have pIn := bound p (mem_singleton_iff.mpr rfl)
  have xIn : x ∈ S := by simpa only [p,kpair.π₂_kpair] using value_in_pairs pIn
  obtain ⟨h,_,_,tails⟩ := sequence_of_natural_function (finiteTail maps) (finiteTail_definable maps)
  have shifts : CarrierTailHistory h := by
    intro t ht i hi
    rw [tails _ (ω_succ_closed ht), tails t ht]
    exact finiteTail_shift maps t hi
  have fn (t : V) (ht : t ∈ (ω : V)) (i : V) (hi : i ∈ (ω : V)) :
      znth (znth h t) i = znth maps (add t i) := by rw [tails t ht, finiteTail_at _ _ hi]
  have systems (t : V) (ht : t ∈ (ω : V)) : CarrierSystem S (znth h t) := by
    constructor
    · intro i hi
      rw [fn t ht i hi]
      exact system.function _ (add_mem_omega t i ht hi)
    · intro i hi
      rw [fn t ht i hi]
      exact system.compares _ (add_mem_omega t i ht hi)
  have original (i : V) (hi : i ∈ (ω : V)) :
      Restricts X (kpair.π₁ (znth history i)) S S (znth (znth h 0) i) := by
    rw [fn 0 zero_mem_ω i hi, zero_add i hi]
    exact reads i hi
  have atTail (i : V) (hi : i ∈ (ω : V)) := add_mem_omega n i hn hi
  have tailStates (i : V) (hi : i ∈ (ω : V)) : IterationState height W X (znth (finiteTail history n) i) := by
    rw [finiteTail_at _ _ hi]
    exact states _ (atTail i hi)
  have r (i : V) (hi : i ∈ (ω : V)) :
      Restricts X (kpair.π₁ (znth (finiteTail history n) i)) S S (znth (znth h n) i) := by
    rw [finiteTail_at _ _ hi, fn n hn i hi]
    exact reads _ (atTail i hi)
  have f (i : V) (hi : i ∈ (ω : V)) : MapAt X (kpair.π₁ (znth (finiteTail history n) i)) S S := by
    rw [finiteTail_at _ _ hi]
    exact fixed _ (atTail i hi)
  have zeroIn : (⟨(0 : V),x⟩ₖ : V) ∈ CarrierPairs S := mem_prod_iff.mpr ⟨0,zero_mem_ω,x,xIn,rfl⟩
  exact (w.bad_at_iff_stage closed clock pairs onto tailStates β r f (systems n hn) zeroIn).trans
    (((carrier_tail_facts S n hn h shifts).2 systems x xIn).trans
      (w.bad_at_iff_stage closed clock pairs onto states β original fixed (systems 0 zero_mem_ω) pIn).symm)

end OpenTuring.Theory.I0.Iteration
