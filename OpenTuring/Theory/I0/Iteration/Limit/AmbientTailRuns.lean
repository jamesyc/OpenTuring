module
public import OpenTuring.Theory.I0.Iteration.Limit.AmbientDirectSystem
public import OpenTuring.Theory.I0.Iteration.Hulls.TailRuns

public section

open OpenTuring.SetTheory.Classes (RelativeConstructible class_mem)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory

open OpenTuring.SetTheory.RelativeHierarchy

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

section Tail

variable {height κ W X U graph history square H maps start initial trace cut : V}
variable (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal)
variable (clock : CarrierRangeClock X) (pairs : square ∈ (X ×ˢ X) ^ X) (onto : range square = X ×ˢ X)
variable (states : ∀ n ∈ (ω : V), IterationState height W X (znth history n))
variable (run : CarrierRun H maps start initial trace) (known : RelativeConstructible X H)
variable (reads : ∀ n ∈ (ω : V), cut ⊆ n → Restricts X (kpair.π₁ (znth history n)) H H (znth maps n))

include w closed clock pairs onto states run known reads

theorem Witness.tail_run_at {c p : V} (hc : c ∈ (ω : V)) (starts : start ⊆ c) (exactAfter : cut ⊆ c)
    (atC : AmbientLimitAt X history (⟨c,znth trace c⟩ₖ : V) p) :
    ∀ n ∈ (ω : V), c ⊆ n → AmbientLimitAt X history (⟨n,znth trace n⟩ₖ : V) p := by
  let P (n : V) := c ⊆ n → AmbientLimitAt X history (⟨n,znth trace n⟩ₖ : V) p
  have defined : ℒₛₑₜ-predicate[V] P := by
    letI := (ambientLimitAt_defines (V := V)).to_definable
    unfold P
    definability
  apply naturalNumber_induction P defined
  · intro before
    have eq : c = (0 : V) := subset_antisymm before (by simpa only [zero_def] using empty_subset c)
    simpa only [eq] using atC
  · intro n hn earlier above
    rcases eq_or_lt_of_le (show (IsOrdinal.nat hc).toOrdinal ≤ (IsOrdinal.nat (ω_succ_closed hn)).toOrdinal from above) with equal | less
    · have eq : c = SetTheory.succ n := congrArg Ordinal.val equal
      simpa only [eq] using atC
    · have le : c ⊆ n := by
        rcases mem_succ_iff.mp (show c ∈ SetTheory.succ n from less) with equal | less
        · simpa only [equal] using (SetTheory.subset_refl n)
        · exact (IsOrdinal.nat hn).toIsTransitive.transitive c less
      have r := reads n hn (subset_trans exactAfter le)
      obtain ⟨y, _, entry⟩ := exists_of_mem_function r.1 (znth trace n) (run.value_mem hn)
      letI := IsFunction.of_mem r.1
      have mapped := (r.map_iff (run.value_mem hn)).mpr entry
      have value := (run.after n hn (subset_trans starts le)).trans (OpenTuring.SetTheory.Graphs.value_of_entry entry)
      have atNext := w.ambient_limit_map_coherent closed clock pairs onto states hn
        (class_mem known (run.value_mem hn)) mapped (earlier le)
      change AmbientLimitAt X history (⟨SetTheory.succ n, znth trace (SetTheory.succ n)⟩ₖ : V) p
      rwa [value]

end Tail

/-- Reading the actual direct-limit class only needs the portion of a
hull trace after its maps have become the exact iteration restrictions. -/
theorem Witness.tail_run_represents {height κ W X U graph history square H maps start initial trace cut : V}
    (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal)
    (clock : CarrierRangeClock X) (pairs : square ∈ (X ×ˢ X) ^ X) (onto : range square = X ×ˢ X)
    (states : ∀ n ∈ (ω : V), IterationState height W X (znth history n))
    (run : CarrierRun H maps start initial trace) (time : start ∈ (ω : V)) (bound : cut ∈ (ω : V))
    (known : RelativeConstructible X H)
    (reads : ∀ n ∈ (ω : V), cut ⊆ n → Restricts X (kpair.π₁ (znth history n)) H H (znth maps n)) :
    ∃ p, AmbientLimitNode X history p ∧ ∃ c ∈ (ω : V), ∀ n ∈ (ω : V), c ⊆ n →
      AmbientLimitAt X history (⟨n,znth trace n⟩ₖ : V) p := by
  obtain ⟨c, hc, starts, exactAfter⟩ := common_time time bound
  obtain ⟨p, atC, _⟩ := w.ambient_limit_map_at closed clock pairs onto states hc (class_mem known (run.value_mem hc))
  exact ⟨p, atC.1, c, hc, w.tail_run_at closed clock pairs onto states run known reads hc starts exactAfter atC⟩

/-- The direct comparison of two limit points is read from the late
values of traces that represent them. -/
theorem Witness.ambient_tail_compare {height κ W X U graph history square p q f g : V}
    (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal)
    (clock : CarrierRangeClock X) (pairs : square ∈ (X ×ˢ X) ^ X) (onto : range square = X ×ˢ X)
    (states : ∀ n ∈ (ω : V), IterationState height W X (znth history n))
    (left : ∃ c ∈ (ω : V), ∀ n ∈ (ω : V), c ⊆ n → AmbientLimitAt X history (⟨n,znth f n⟩ₖ : V) p)
    (right : ∃ c ∈ (ω : V), ∀ n ∈ (ω : V), c ⊆ n → AmbientLimitAt X history (⟨n,znth g n⟩ₖ : V) q) :
    (AmbientCompare Eq X history p q ↔ TailValueCompare Eq f g) ∧
      (AmbientCompare (fun a b : V => a ∈ b) X history p q ↔ TailValueCompare (fun a b : V => a ∈ b) f g) := by
  obtain ⟨c, hc, atLeft⟩ := left
  obtain ⟨d, hd, atRight⟩ := right
  obtain ⟨b, hb, cb, db⟩ := common_time hc hd
  have reads (n : V) (hn : n ∈ (ω : V)) (late : b ⊆ n) :
      (AmbientCompare Eq X history p q ↔ znth f n = znth g n) ∧
      (AmbientCompare (fun a b : V => a ∈ b) X history p q ↔ znth f n ∈ znth g n) := by
    have l := atLeft n hn (subset_trans cb late)
    have r := atRight n hn (subset_trans db late)
    have lp := l.2
    have rq := r.2
    have relative {x : V} (node : AmbientNode X (⟨n,x⟩ₖ : V)) : RelativeConstructible X x := by
      simpa only [kpair.π₂_kpair] using node.2.2
    have leftIn := relative lp.nodes.1
    have rightIn := relative rq.nodes.1
    have read := w.ambient_compare_at_same_time closed clock pairs onto states hn leftIn rightIn
    have join {x y z : V} (xy : AmbientCompare Eq X history x y) (yz : AmbientCompare Eq X history y z) :=
      w.ambient_agrees_trans closed clock pairs onto states xy yz
    exact ⟨(show AmbientCompare Eq X history p q ↔ _ from
        ⟨fun h => join (join lp h) (ambient_agrees_symm rq), fun h => join (join (ambient_agrees_symm lp) h) rq⟩).trans read.1,
      w.ambient_limit_map_mem_iff closed clock pairs onto states hn leftIn rightIn l r⟩
  have finish {R : V → V → Prop}
      (atTime : ∀ n ∈ (ω : V), b ⊆ n → (AmbientCompare R X history p q ↔ R (znth f n) (znth g n))) :
      AmbientCompare R X history p q ↔ TailValueCompare R f g := by
    constructor
    · intro compares
      exact ⟨b, hb, fun n hn late => (atTime n hn late).mp compares⟩
    · rintro ⟨c, hc, holds⟩
      obtain ⟨n, hn, bn, cn⟩ := common_time hb hc
      exact (atTime n hn bn).mpr (holds n hn cn)
  exact ⟨finish (fun n hn cut => (reads n hn cut).1), finish (fun n hn cut => (reads n hn cut).2)⟩

end OpenTuring.Theory.I0.Iteration
