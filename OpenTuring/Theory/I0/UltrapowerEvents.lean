module
public import OpenTuring.Theory.I0.Representatives
public import OpenTuring.Theory.I0.DerivedMeasure

/-! Measure-large events on representatives of the constructible ultrapower. -/
@[expose] public section

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint)

namespace OpenTuring.Theory.I0

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Classes OpenTuring.SetTheory.Recursion

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {X U : V}

local notation "W" => ConstructiblePoint X
local notation "C" => basePoint X

def Large (U : V) (P : W → Prop) : Prop :=
  ∃ A : W, A.val ∈ U ∧ ∀ t ∈ A, P t

theorem Large.all_carrier (filter : ConstructibleUltrafilter X U) {P : W → Prop} (h : ∀ t ∈ C, P t) :
    Large U P :=
  ⟨C, filter.carrier, h⟩

theorem large_congr_on_carrier (filter : ConstructibleUltrafilter X U) {P Q : W → Prop}
    (h : ∀ t ∈ C, P t ↔ Q t) : Large U P ↔ Large U Q := by
  exact ⟨fun ⟨A, hA, p⟩ => ⟨A, hA, fun t ht => (h t ((filter.confined A.val hA).1 t.val ht)).mp (p t ht)⟩,
    fun ⟨A, hA, q⟩ => ⟨A, hA, fun t ht => (h t ((filter.confined A.val hA).1 t.val ht)).mpr (q t ht)⟩⟩

variable [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem large_or (filter : ConstructibleUltrafilter X U) {P Q : W → Prop}
    (defined : ℒₛₑₜ-predicate[W] P) : Large U (fun t => P t ∨ Q t) ↔ Large U P ∨ Large U Q := by
  constructor
  · rintro ⟨A, measured, disj⟩
    let B := sep C P defined
    have yes (t : W) : t ∈ B ↔ t ∈ C ∧ P t := mem_sep_iff
    rcases filter.decides B.val (fun t ht => by
      let x : W := ⟨t, class_mem B.property ht⟩
      exact ((yes x).mp ht).1) B.property with choose | ⟨D, hD, complements⟩
    · exact .inl ⟨B, choose, fun t ht => ((yes t).mp ht).2⟩
    · obtain ⟨E, hE, insideA, insideD⟩ := filter.intersection A.val measured D hD
      let kept : W := ⟨E, (filter.confined _ hE).2.1⟩
      refine .inr ⟨kept, hE, fun t ht => ?_⟩
      have htC : t ∈ C := (filter.confined _ hE).1 _ ht
      have miss : ¬t ∈ B := (complements t.val htC).mp (insideD _ ht)
      exact (disj t (insideA _ ht)).resolve_left (fun hp => miss ((yes t).mpr ⟨htC, hp⟩))
  · rintro (⟨A, m, law⟩ | ⟨A, m, law⟩)
    · exact ⟨A, m, fun t ht => .inl (law t ht)⟩
    · exact ⟨A, m, fun t ht => .inr (law t ht)⟩

set_option maxHeartbeats 500000 in
theorem representative_equal (filter : ConstructibleUltrafilter X U) (f g : Representative X) :
    CodeEqual U f.graph.val g.graph.val ↔ Large U (fun t => value f.graph t = value g.graph t) := by
  rw [codeEqual_read]
  constructor
  · rintro ⟨A, hA, reads⟩
    let a : W := ⟨A, (filter.confined A hA).2.1⟩
    refine ⟨a, hA, fun t ht => ?_⟩
    obtain ⟨y, fy, gy⟩ := reads t.val ht
    let z : W := ⟨y, (class_pair_components f.graph fy).2⟩
    have carrier : t ∈ C := (filter.confined A hA).1 t.val ht
    have vf := f.value_of_entry t z carrier ((class_entry_iff f.graph t z).mpr fy)
    have vg := g.value_of_entry t z carrier ((class_entry_iff g.graph t z).mpr gy)
    exact vf.trans vg.symm
  · rintro ⟨A, hA, reads⟩
    refine ⟨A.val, hA, fun t ht => ?_⟩
    let x : W := ⟨t, class_mem A.property ht⟩
    have carrier : x ∈ C := (filter.confined A.val hA).1 t ht
    have fEdge : (⟨x, value f.graph x⟩ₖ : W) ∈ f.graph := f.value_entry x carrier
    have gEdge : (⟨x, value g.graph x⟩ₖ : W) ∈ g.graph := g.value_entry x carrier
    let y : W := value f.graph x
    have other : (⟨x,y⟩ₖ : W) ∈ g.graph := by
      change (⟨x, value f.graph x⟩ₖ : W) ∈ g.graph
      rw [reads x ht]
      exact gEdge
    exact ⟨y.val, (class_entry_iff f.graph x y).mp fEdge, (class_entry_iff g.graph x y).mp other⟩

set_option maxHeartbeats 500000 in
theorem representative_member (filter : ConstructibleUltrafilter X U) (f g : Representative X) :
    CodeMember U f.graph.val g.graph.val ↔ Large U (fun t => value f.graph t ∈ value g.graph t) := by
  rw [codeMember_read]
  constructor
  · rintro ⟨A, hA, reads⟩
    let a : W := ⟨A, (filter.confined A hA).2.1⟩
    refine ⟨a, hA, fun t ht => ?_⟩
    obtain ⟨x, y, fx, gy, edge⟩ := reads t.val ht
    let p : W := ⟨x, (class_pair_components f.graph fx).2⟩
    let q : W := ⟨y, (class_pair_components g.graph gy).2⟩
    have carrier : t ∈ C := (filter.confined A hA).1 t.val ht
    have vf := f.value_of_entry t p carrier ((class_entry_iff f.graph t p).mpr fx)
    have vg := g.value_of_entry t q carrier ((class_entry_iff g.graph t q).mpr gy)
    rw [vf, vg]
    exact edge
  · rintro ⟨A, hA, reads⟩
    refine ⟨A.val, hA, fun t ht => ?_⟩
    let x : W := ⟨t, class_mem A.property ht⟩
    have carrier : x ∈ C := (filter.confined A.val hA).1 t ht
    let a : W := value f.graph x
    let b : W := value g.graph x
    exact ⟨a.val, b.val,
      (class_entry_iff f.graph x a).mp (f.value_entry x carrier),
      (class_entry_iff g.graph x b).mp (g.value_entry x carrier), reads x ht⟩

end OpenTuring.Theory.I0
