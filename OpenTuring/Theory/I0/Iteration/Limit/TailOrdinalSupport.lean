module
public import OpenTuring.Theory.I0.Iteration.Hulls.FixedHullCoverage

public section

open OpenTuring.SetTheory.Classes (class_mem)

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (ConstructiblePoint class_zf TransitiveClass)

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.RelativeHierarchy

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Bound all entry stabilisation times of a tuple of model-finite length,
including when the length is nonstandard. -/
theorem tuple_eventually_fixed {height W X history : V}
    (states : ∀ n ∈ (ω : V), IterationState height W X (znth history n)) (s : ConstructiblePoint X) :
    letI := class_zf X
    Seq s → lh s ∈ (ω : ConstructiblePoint X) →
    (∀ i ∈ lh s, ∃ t ∈ (ω : V), ∀ n ∈ (ω : V), t ⊆ n →
      MapAt X (kpair.π₁ (znth history n)) (znth s i).val (znth s i).val) →
    ∃ c ∈ (ω : V), ∀ n ∈ (ω : V), c ⊆ n → MapAt X (kpair.π₁ (znth history n)) s.val s.val := by
  letI := class_zf X
  let Point := ConstructiblePoint X
  intro seq finite stabilizes
  let len := lh s.val
  let stays (i n : V) := MapAt X (kpair.π₁ (znth history n)) (znth s.val i) (znth s.val i)
  have lenVal : (lh s).val = len := class_lh_val s
  have lenFinite : len ∈ (ω : V) := by
    have raw : (lh s).val ∈ (ω : Point).val := finite
    rwa [lenVal, (TransitiveClass.omega_val TransitiveClass.ContainsOmega.omega_mem)] at raw
  let P (k : V) := ∃ t ∈ (ω : V), ∀ i ∈ k, i ∈ len → ∀ n ∈ (ω : V), t ⊆ n → stays i n
  have defined : ℒₛₑₜ-predicate[V] P := by
    letI := mapAt_definable_with_measure X
    unfold P stays
    definability
  have one (i : V) (inside : i ∈ len) : ∃ t ∈ (ω : V), ∀ n ∈ (ω : V), t ⊆ n → stays i n := by
    have inClass : i ∈ (lh s).val := lenVal.symm ▸ inside
    let k : Point := ⟨i, class_mem (lh s).property inClass⟩
    simpa only [stays, class_znth_val] using stabilizes k inClass
  have all : ∀ k ∈ (ω : V), P k := by
    apply naturalNumber_induction P defined
    · refine ⟨0, zero_mem_ω, fun i hi => ?_⟩
      have empty : i ∈ (∅ : V) := hi
      exact (not_mem_empty empty).elim
    · intro k _ previous
      obtain ⟨t, ht, covers⟩ := previous
      by_cases inLen : k ∈ len
      · obtain ⟨u, hu, atK⟩ := one k inLen
        obtain ⟨c, hc, tc, uc⟩ := common_time ht hu
        refine ⟨c, hc, fun i hi belongs n hn after => ?_⟩
        rcases mem_succ_iff.mp hi with rfl | hi
        · exact atK n hn (subset_trans uc after)
        · exact covers i hi belongs n hn (subset_trans tc after)
      · refine ⟨t, ht, fun i hi belongs => ?_⟩
        rcases mem_succ_iff.mp hi with rfl | hi
        · exact (inLen belongs).elim
        · exact covers i hi belongs
  obtain ⟨c, hc, fixed⟩ := all len lenFinite
  refine ⟨c, hc, fun n hn later => ?_⟩
  obtain ⟨_, state⟩ := (states n hn).2
  apply state.fixes_parameter_tuple s seq finite
  intro i hi
  have raw : i.val ∈ len := lenVal ▸ (show i.val ∈ (lh s).val from hi)
  simpa only [class_znth_val] using fixed i.val raw raw n hn later

/-- An internally finite tuple of ordinals has a single starting time
after which each actual iterate fixes the tuple. -/
theorem Witness.ordinal_support_eventually_fixed {height κ W X U graph history square : V}
    (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal)
    (clock : CarrierRangeClock X) (pairs : square ∈ (X ×ˢ X) ^ X) (onto : range square = X ×ˢ X)
    (start : znth history 0 = (⟨U, graph⟩ₖ : V))
    (each : ∀ n ∈ (ω : V), IterationState height W X (znth history n) ∧ Advances X (znth history n) (znth history (SetTheory.succ n)))
    (s : ConstructiblePoint X) :
    letI := class_zf X
    Seq s → lh s ∈ (ω : ConstructiblePoint X) → (∀ i ∈ lh s, IsOrdinal (znth s i)) →
      ∃ c ∈ (ω : V), ∀ n ∈ (ω : V), c ⊆ n → MapAt X (kpair.π₁ (znth history n)) s.val s.val := by
  letI := class_zf X
  intro seq finite ordinals
  apply tuple_eventually_fixed (fun n hn => (each n hn).1) s seq finite
  intro i hi
  let α := ((TransitiveClass.ordinal_iff (znth s i)).mp (ordinals i hi)).toOrdinal
  obtain ⟨t, ht, agrees⟩ := w.iteration_ordinals_eventually_fixed closed clock pairs onto start each α
  exact ⟨SetTheory.succ t, ω_succ_closed ht, fun n hn late => agrees n hn (late _ (mem_succ_self t))⟩

end OpenTuring.Theory.I0.Iteration
