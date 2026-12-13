module
public import OpenTuring.Theory.I0.Iteration.Ultrapower.ClassMap
public import OpenTuring.Theory.I0.Iteration.Limit.AmbientDirectSystem

public section

open OpenTuring.SetTheory.Classes (RelativeConstructible class_mem relativeConstructibleStage stage_in_class)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (ConstructiblePoint TransitiveClass)

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Formula)

open OpenTuring.OmegaInterpretation (mem_ofNat_iff)
open OpenTuring.SetTheory.RelativeHierarchy

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Elementarity propagates along a tuple of traces by induction on
the model's own naturals, including its nonstandard times. -/
theorem ambient_truth_along_runs {height W X history S maps start : V} {k : Nat}
    (states : ∀ t ∈ (ω : V), IterationState height W X (znth history t))
    (present : RelativeConstructible X S)
    (reads : ∀ t ∈ (ω : V), Restricts X (kpair.π₁ (znth history t)) S S (znth maps t))
    (φ : Formula k) (args traces : Fin k → V)
    (runs : ∀ i, CarrierRun S maps start (args i) (traces i)) :
    ∀ t ∈ (ω : V), ((TransitiveClass.relativize (RelativeConstructible X) φ).Eval (fun i => znth (traces i) t) id ↔ (TransitiveClass.relativize (RelativeConstructible X) φ).Eval args id) := by
  let P (t : V) := (TransitiveClass.relativize (RelativeConstructible X) φ).Eval (fun i => znth (traces i) t) id ↔ (TransitiveClass.relativize (RelativeConstructible X) φ).Eval args id
  have defined : ℒₛₑₜ-predicate[V] P := by
    have formula : (ℒₛₑₜ).Definable (fun v : Fin k → V => (TransitiveClass.relativize (RelativeConstructible X) φ).Eval v id) := ⟨TransitiveClass.relativize (RelativeConstructible X) φ, fun _ => Iff.rfl⟩
    have current (i : Fin k) : (ℒₛₑₜ).DefinableFunction (fun t : Fin 1 → V => znth (traces i) (t 0)) := by
      definability
    have now := Definable.substitution (f := fun i t => znth (traces i) (t 0)) formula current
    have initial := Definable.substitution (f := fun i (_ : Fin 1 → V) => args i) formula
      (fun i => DefinableFunction.const (args i))
    exact ((now.imp initial).and (initial.imp now)).of_iff fun _ => iff_iff_implies_and_implies
  apply naturalNumber_induction P defined
  · have same : (fun i => znth (traces i) 0) = args := funext fun i => (runs i).first
    change (TransitiveClass.relativize (RelativeConstructible X) φ).Eval (fun i => znth (traces i) 0) id ↔ (TransitiveClass.relativize (RelativeConstructible X) φ).Eval args id
    rw [same]
  · intro t ht before
    change (TransitiveClass.relativize (RelativeConstructible X) φ).Eval (fun i => znth (traces i) (SetTheory.succ t)) id ↔ (TransitiveClass.relativize (RelativeConstructible X) φ).Eval args id
    by_cases active : start ⊆ t
    · obtain ⟨_, state⟩ := (states t ht).2
      let row (s : V) (hs : s ∈ (ω : V)) (i : Fin k) : ConstructiblePoint X :=
        ⟨znth (traces i) s, class_mem present ((runs i).value_mem hs)⟩
      have same : state.classMap ∘ row t ht = row (SetTheory.succ t) (ω_succ_closed ht) := by
        funext i
        have xIn := (runs i).value_mem ht
        obtain ⟨image, _, entry⟩ := exists_of_mem_function (reads t ht).1 (znth (traces i) t) xIn
        letI := IsFunction.of_mem (reads t ht).1
        have exactImage := state.classMap_value (row t ht i) image (((reads t ht).map_iff xIn).mpr entry)
        apply Subtype.ext
        change (state.classMap (row t ht i)).val = znth (traces i) (SetTheory.succ t)
        rw [exactImage, (runs i).after t ht active, OpenTuring.SetTheory.Graphs.value_of_entry entry]
      have evaluates := state.classMap_elementary φ (row t ht)
      rw [same] at evaluates
      have step := (TransitiveClass.relativize_eval (P := RelativeConstructible X) φ (row t ht)).trans
        (evaluates.trans (TransitiveClass.relativize_eval (P := RelativeConstructible X) φ (row (SetTheory.succ t) (ω_succ_closed ht))).symm)
      exact step.symm.trans before
    · have same : (fun i => znth (traces i) (SetTheory.succ t)) = (fun i => znth (traces i) t) :=
        funext fun i => (runs i).before t ht active
      rw [same]
      exact before

/-- Move a tuple to a later time, preserving its limit representatives
and its truth in the constructible model. -/
theorem Witness.ambient_tuple_transport {height κ W X U graph history square n m : V} {k : Nat}
    (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal)
    (clock : CarrierRangeClock X) (pairs : square ∈ (X ×ˢ X) ^ X) (onto : range square = X ×ˢ X)
    (states : ∀ t ∈ (ω : V), IterationState height W X (znth history t))
    (start : n ∈ (ω : V)) (time : m ∈ (ω : V)) (later : n ⊆ m) (φ : Formula k)
    (args : Fin k → ConstructiblePoint X) (points : Fin k → V)
    (atStart : ∀ i, AmbientLimitAt X history (⟨n,(args i).val⟩ₖ : V) (points i)) :
    ∃ next : Fin k → ConstructiblePoint X,
      (∀ i, AmbientLimitAt X history (⟨m,(next i).val⟩ₖ : V) (points i)) ∧
      (φ.eval ((· ∈ ·) : ConstructiblePoint X → ConstructiblePoint X → Prop) next ↔ φ.eval ((· ∈ ·) : ConstructiblePoint X → ConstructiblePoint X → Prop) args) := by
  let raw (i : Fin k) : V := ⟨n,(args i).val⟩ₖ
  let list := vecToSeq raw
  have listSeq : Seq list := vecToSeq_seq raw
  have nodes (p : V) (hp : p ∈ range list) : AmbientNode X p := by
    obtain ⟨j, entry⟩ := mem_range_iff.mp hp
    have finite : j ∈ (k : V) := (lh_vecToSeq raw) ▸ listSeq.lt_lh_of_mem entry
    obtain ⟨i, rfl⟩ := mem_ofNat_iff.mp finite
    letI := listSeq.IsFunction
    have same := IsFunction.unique entry (mem_vectoSeq raw i)
    exact same.symm ▸ ambient_pair_node start (args i).property
  obtain ⟨β, bound, maps, system, reads, _⟩ := w.ambient_stage_diagram_covers closed clock pairs onto states nodes
  let S := relativeConstructibleStage X β.val
  have oldIn (i : Fin k) : raw i ∈ CarrierPairs S :=
    bound _ (mem_range_of_kpair_mem (mem_vectoSeq raw i))
  have path (i : Fin k) : ∃ f, CarrierRun S maps n (args i).val f := by
    simpa only [raw, kpair.π₁_kpair, kpair.π₂_kpair] using system.run (oldIn i)
  classical
  let trace (i : Fin k) := Classical.choose (path i)
  have runs (i : Fin k) : CarrierRun S maps n (args i).val (trace i) := Classical.choose_spec (path i)
  let new (i : Fin k) : ConstructiblePoint X := ⟨znth (trace i) m, class_mem (stage_in_class X β) ((runs i).value_mem time)⟩
  refine ⟨new, ?_, ?_⟩
  · intro i
    have newIn : (⟨m,(new i).val⟩ₖ : V) ∈ CarrierPairs S :=
      mem_prod_iff.mpr ⟨m, time, _, (runs i).value_mem time, rfl⟩
    have run : CarrierRun S maps (kpair.π₁ (raw i)) (kpair.π₂ (raw i)) (trace i) := by
      simpa only [raw, kpair.π₁_kpair, kpair.π₂_kpair] using runs i
    have same := (w.ambient_compare_iff_stage closed clock pairs onto states β reads (oldIn i) newIn).mpr
      (system.agrees_with_run run time (by simpa only [raw, kpair.π₁_kpair] using later))
    exact ⟨(atStart i).1, w.ambient_agrees_trans closed clock pairs onto states (ambient_agrees_symm same) (atStart i).2⟩
  · exact (TransitiveClass.relativize_eval (P := RelativeConstructible X) φ new).symm.trans ((ambient_truth_along_runs states (stage_in_class X β) reads φ
      (fun i => (args i).val) trace runs m time).trans (TransitiveClass.relativize_eval (P := RelativeConstructible X) φ args))

abbrev AmbientLimitPoint (X history : V) := {p : V // AmbientLimitNode X history p}

abbrev ambientLimitMem (X history : V) (p q : AmbientLimitPoint X history) : Prop :=
  AmbientCompare (fun a b : V => a ∈ b) X history p.val q.val

/-- Truth in the ambient direct limit agrees with truth in any component
from which the assignment is read. -/
theorem Witness.ambient_limit_eval_iff {height κ W X U graph history square : V}
    (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal)
    (clock : CarrierRangeClock X) (pairs : square ∈ (X ×ˢ X) ^ X) (onto : range square = X ×ˢ X)
    (states : ∀ t ∈ (ω : V), IterationState height W X (znth history t)) {k : Nat} (φ : Formula k) :
    ∀ t ∈ (ω : V), ∀ args : Fin k → ConstructiblePoint X, ∀ points : Fin k → AmbientLimitPoint X history,
      (∀ i, AmbientLimitAt X history (⟨t,(args i).val⟩ₖ : V) (points i).val) →
      (φ.eval ((· ∈ ·) : ConstructiblePoint X → ConstructiblePoint X → Prop) args ↔ φ.eval (ambientLimitMem X history) points) := by
  induction φ with
  | mem i j =>
    intro t ht args points reads
    exact (w.ambient_limit_map_mem_iff closed clock pairs onto states ht (args i).property (args j).property
      (reads i) (reads j)).symm
  | eq i j =>
    intro t ht args points reads
    change args i = args j ↔ points i = points j
    constructor
    · intro equal
      have unique := w.ambient_limit_map_at closed clock pairs onto states ht (args i).property
      have same := congrArg (fun a : ConstructiblePoint X => (⟨t,a.val⟩ₖ : V)) equal
      exact Subtype.ext (unique.unique (reads i) (same.symm ▸ reads j))
    · intro equal
      have right := (reads j).2
      rw [← congrArg Subtype.val equal] at right
      have compared := w.ambient_agrees_trans closed clock pairs onto states (reads i).2 (ambient_agrees_symm right)
      exact Subtype.ext ((w.ambient_compare_at_same_time closed clock pairs onto states ht (args i).property
        (args j).property).1.mp compared)
  | bot => exact fun _ _ _ _ _ => Iff.rfl
  | imp a b left right =>
    intro t ht args points reads
    exact imp_congr (left t ht args points reads) (right t ht args points reads)
  | @ex k body ih =>
    intro t ht args points reads
    change (∃ a, body.eval ((· ∈ ·) : ConstructiblePoint X → ConstructiblePoint X → Prop) (Fin.cases a args)) ↔
      ∃ p, body.eval (ambientLimitMem X history) (Fin.cases p points)
    constructor
    · rintro ⟨a, holds⟩
      obtain ⟨p, value, _⟩ := w.ambient_limit_map_at closed clock pairs onto states ht a.property
      let point : AmbientLimitPoint X history := ⟨p, value.1⟩
      refine ⟨point, (ih t ht (Fin.cases a args) (Fin.cases point points) ?_).mp holds⟩
      intro i
      induction i using Fin.cases with
      | zero => exact value
      | succ i => exact reads i
    · rintro ⟨point, holds⟩
      obtain ⟨m, hm, tm, pm⟩ := common_time ht point.property.1.2.1
      obtain ⟨a, present, atM⟩ := w.ambient_limit_at_later_time closed clock pairs onto states
        (w.ambient_limit_reads_self closed clock pairs onto states point.property) hm pm
      obtain ⟨new, newReads, preserves⟩ := w.ambient_tuple_transport closed clock pairs onto states ht hm tm
        (.ex body) args (fun i => (points i).val) reads
      let argument : ConstructiblePoint X := ⟨a, present⟩
      have yes := (ih m hm (Fin.cases argument new) (Fin.cases point points) (by
        intro i
        induction i using Fin.cases with
        | zero => exact atM
        | succ i => exact newReads i)).mpr holds
      exact preserves.mp ⟨argument, yes⟩

end OpenTuring.Theory.I0.Iteration
