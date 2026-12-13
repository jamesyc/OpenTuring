module
public import OpenTuring.Theory.I0.Iteration.Limit.AmbientLimit

public section

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory

open OpenTuring.SetTheory.Classes (RelativeConstructible relativeConstructibleStage)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "E" => (fun (x y : V) => x ∈ y)

theorem ambient_pair_node {X n a : V} (time : n ∈ (ω : V)) (inside : RelativeConstructible X a) :
    AmbientNode X (⟨n,a⟩ₖ : V) := by
  simp only [AmbientNode, kpair.π₁_kpair, kpair.π₂_kpair, eq_self, true_and]
  exact ⟨time, inside⟩

theorem CarrierSystem.agrees_with_run {S maps p trace m : V} (system : CarrierSystem S maps)
    (run : CarrierRun S maps (kpair.π₁ p) (kpair.π₂ p) trace) (time : m ∈ (ω : V)) (later : kpair.π₁ p ⊆ m) :
    CarrierCompare Eq S maps p (⟨m,znth trace m⟩ₖ : V) := by
  let y := znth trace m
  let r : V := ⟨m,y⟩ₖ
  have rIn : r ∈ CarrierPairs S := mem_prod_iff.mpr ⟨m, time, y, run.value_mem time, rfl⟩
  obtain ⟨second, secondRun⟩ := system.run rIn
  have atM : znth second m = y := by
    simpa only [r, kpair.π₁_kpair, kpair.π₂_kpair] using secondRun.at_start (time_in_pairs rIn)
  exact ⟨m, time, later, by simp, trace, second, run, secondRun, atM.symm⟩

section Iteration

variable {height κ W X U graph history square : V}
variable (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal)
variable (clock : CarrierRangeClock X) (pairs : square ∈ (X ×ˢ X) ^ X) (onto : range square = X ×ˢ X)
variable (states : ∀ n ∈ (ω : V), IterationState height W X (znth history n))

include w closed clock pairs onto states

/-- Representatives with a common start time compare as their
original values at that time. -/
theorem Witness.ambient_compare_at_same_time {n a b : V}
    (time : n ∈ (ω : V)) (left : RelativeConstructible X a) (right : RelativeConstructible X b) :
    (AmbientCompare Eq X history (⟨n,a⟩ₖ : V) (⟨n,b⟩ₖ : V) ↔ a = b) ∧
      (AmbientCompare E X history (⟨n,a⟩ₖ : V) (⟨n,b⟩ₖ : V) ↔ a ∈ b) := by
  let p : V := ⟨n,a⟩ₖ
  let q : V := ⟨n,b⟩ₖ
  have nodes (r : V) (hr : r ∈ ({p,q} : V)) : AmbientNode X r := by
    rcases mem_insert.mp hr with rfl | tail
    · exact ambient_pair_node time left
    · exact (mem_singleton_iff.mp tail).symm ▸ ambient_pair_node time right
  obtain ⟨β, bound, maps, system, reads, _⟩ := w.ambient_stage_diagram_covers closed clock pairs onto states nodes
  let S := relativeConstructibleStage X β.val
  have pIn := bound p (mem_insert.mpr (.inl rfl))
  have qIn := bound q (mem_insert.mpr (.inr (mem_singleton_iff.mpr rfl)))
  obtain ⟨f, fRun⟩ := system.run pIn
  obtain ⟨g, gRun⟩ := system.run qIn
  have atA : znth f n = a := by simpa only [p, kpair.π₁_kpair, kpair.π₂_kpair] using fRun.at_start (time_in_pairs pIn)
  have atB : znth g n = b := by simpa only [q, kpair.π₁_kpair, kpair.π₂_kpair] using gRun.at_start (time_in_pairs qIn)
  have compare (R : V → V → Prop) (defined : ℒₛₑₜ-relation[V] R)
      (preserves : ∀ t ∈ (ω : V), ∀ x ∈ S, ∀ y ∈ S,
        R x y ↔ R (value (znth maps t) x) (value (znth maps t) y)) :
      AmbientCompare R X history p q ↔ R a b := by
    have actual := w.ambient_compare_iff_stage closed clock pairs onto states β (R := R) reads pIn qIn
    have atN := carrierCompare_iff_at defined preserves fRun gRun time
      (show kpair.π₁ p ⊆ n by simp [p]) (show kpair.π₁ q ⊆ n by simp [q])
    rw [atA, atB] at atN
    exact actual.trans atN
  exact ⟨compare Eq (by definability) (fun t ht x hx y hy => (system.compares t ht x hx y hy).1),
    compare E (by definability) (fun t ht x hx y hy => (system.compares t ht x hx y hy).2)⟩

/-- Advancing once along the actual class map gives an equivalent representative. -/
theorem Witness.ambient_agrees_with_advance {n a b : V} (time : n ∈ (ω : V)) (inside : RelativeConstructible X a)
    (edge : MapAt X (kpair.π₁ (znth history n)) a b) :
    AmbientCompare Eq X history (⟨n,a⟩ₖ : V) (⟨SetTheory.succ n,b⟩ₖ : V) := by
  let p : V := ⟨n,a⟩ₖ
  obtain ⟨β, bound, maps, system, reads, _⟩ := w.ambient_stage_diagram_covers closed clock pairs onto states
    (A := ({p} : V)) (fun z hz => (mem_singleton_iff.mp hz).symm ▸ ambient_pair_node time inside)
  have pIn := bound p (mem_singleton_iff.mpr rfl)
  have aIn := value_in_pairs pIn
  rw [show kpair.π₂ p = a from kpair.π₂_kpair n a] at aIn
  have edgeB := ((reads n time).map_iff aIn).mp edge
  letI := IsFunction.of_mem (reads n time).1
  have valueB := OpenTuring.SetTheory.Graphs.value_of_entry edgeB
  have nextIn : (⟨SetTheory.succ n,b⟩ₖ : V) ∈ CarrierPairs (relativeConstructibleStage X β.val) :=
    mem_prod_iff.mpr ⟨_, ω_succ_closed time, _, (mem_of_mem_functions (reads n time).1 edgeB).2, rfl⟩
  apply (w.ambient_compare_iff_stage closed clock pairs onto states β reads pIn nextIn).mpr
  simpa only [valueB] using system.agrees_with_advance time aIn

theorem Witness.ambient_limit_map_at {n a : V} (time : n ∈ (ω : V)) (inside : RelativeConstructible X a) :
    ∃! p, AmbientLimitAt X history (⟨n,a⟩ₖ : V) p :=
  w.ambient_limit_at_unique closed clock pairs onto states (ambient_pair_node time inside)

theorem Witness.ambient_limit_map_coherent {n a b p : V} (time : n ∈ (ω : V)) (inside : RelativeConstructible X a)
    (edge : MapAt X (kpair.π₁ (znth history n)) a b)
    (atCurrent : AmbientLimitAt X history (⟨n,a⟩ₖ : V) p) :
    AmbientLimitAt X history (⟨SetTheory.succ n,b⟩ₖ : V) p :=
  ⟨atCurrent.1, w.ambient_agrees_trans closed clock pairs onto states
    (ambient_agrees_symm (w.ambient_agrees_with_advance closed clock pairs onto states time inside edge)) atCurrent.2⟩

theorem Witness.ambient_limit_map_mem_iff {n a b p q : V} (time : n ∈ (ω : V))
    (left : RelativeConstructible X a) (right : RelativeConstructible X b)
    (atLeft : AmbientLimitAt X history (⟨n,a⟩ₖ : V) p) (atRight : AmbientLimitAt X history (⟨n,b⟩ₖ : V) q) :
    AmbientCompare E X history p q ↔ a ∈ b :=
  (w.ambient_membership_respects_agreement closed clock pairs onto states atLeft.2 atRight.2).symm.trans
    (w.ambient_compare_at_same_time closed clock pairs onto states time left right).2

/-- A limit point remains in the image of every time after a chosen representative. -/
theorem Witness.ambient_limit_at_later_time {p q m : V} (atStart : AmbientLimitAt X history p q)
    (time : m ∈ (ω : V)) (later : kpair.π₁ p ⊆ m) :
    ∃ y, RelativeConstructible X y ∧ AmbientLimitAt X history (⟨m,y⟩ₖ : V) q := by
  have hp := atStart.2.nodes.1
  obtain ⟨β, bound, maps, system, reads, _⟩ := w.ambient_stage_diagram_covers closed clock pairs onto states
    (A := ({p} : V)) (fun z hz => (mem_singleton_iff.mp hz).symm ▸ hp)
  let S := relativeConstructibleStage X β.val
  have pIn := bound p (mem_singleton_iff.mpr rfl)
  obtain ⟨trace, run⟩ := system.run pIn
  let y := znth trace m
  let r : V := ⟨m,y⟩ₖ
  have yIn : y ∈ S := run.value_mem time
  have rIn : r ∈ CarrierPairs S := mem_prod_iff.mpr ⟨m, time, y, yIn, rfl⟩
  have sameAtStage : CarrierCompare Eq S maps p r := system.agrees_with_run run time later
  have same := (w.ambient_compare_iff_stage closed clock pairs onto states β reads pIn rIn).mpr sameAtStage
  exact ⟨y, OpenTuring.SetTheory.Classes.class_mem (OpenTuring.SetTheory.Classes.stage_in_class X β) yIn, atStart.1,
    w.ambient_agrees_trans closed clock pairs onto states (ambient_agrees_symm same) atStart.2⟩

theorem Witness.ambient_limit_reads_self {p : V} (hp : AmbientLimitNode X history p) :
    AmbientLimitAt X history p p := by
  obtain ⟨β, bound, maps, system, reads, _⟩ := w.ambient_stage_diagram_covers closed clock pairs onto states
    (A := ({p} : V)) (fun z hz => (mem_singleton_iff.mp hz).symm ▸ hp.1)
  have pIn := bound p (mem_singleton_iff.mpr rfl)
  exact ⟨hp, (w.ambient_compare_iff_stage closed clock pairs onto states β reads pIn pIn).mpr
    (system.agrees_refl pIn)⟩

end Iteration
end OpenTuring.Theory.I0.Iteration
