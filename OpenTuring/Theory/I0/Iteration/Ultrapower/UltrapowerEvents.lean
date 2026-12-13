module
public import OpenTuring.Theory.I0.Iteration.Ultrapower.DerivedUltrafilter
public import OpenTuring.Theory.I0.Iteration.Ultrapower.UltrapowerRepresentatives

public section

open OpenTuring.SetTheory.Classes (base_in_class class_mem)

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint)

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.AssignmentCode (At)
open OpenTuring.SetTheory.Classes (ultrapowerEqDef ultrapowerMemDef)
open OpenTuring.SetTheory.Coding.SetAssignments (at_defines)
open OpenTuring.SetTheory.RelativeHierarchy

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {X : V} [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "E" => (fun (x y : V) => x ∈ y)
local notation "Point" => ConstructiblePoint X

noncomputable def event (P : Point → Prop) (defined : ℒₛₑₜ-predicate P) : Point :=
  sep (basePoint X) P defined

theorem mem_event (P : Point → Prop) (defined : ℒₛₑₜ-predicate P) (t : Point) :
    t.val ∈ (event P defined).val ↔ t.val ∈ X ∧ P t := by
  change t ∈ event P defined ↔ t ∈ basePoint X ∧ P t
  rw [event, mem_sep_iff]

theorem event_subset (P : Point → Prop) (defined : ℒₛₑₜ-predicate P) : (event P defined).val ⊆ X := by
  intro t ht
  let point : Point := ⟨t, class_mem (event P defined).property ht⟩
  exact ((mem_event P defined point).mp ht).1

/-- The witness-set clauses in the ultrapower definitions are equivalent
to membership of the full truth set in the ultrafilter. -/
theorem event_large_iff {U : V} (filter : UltrafilterOn X U) (P : Point → Prop) (defined : ℒₛₑₜ-predicate P)
    (Q : V → Prop) (reads : ∀ t : Point, t.val ∈ X → (Q t.val ↔ P t)) :
    (event P defined).val ∈ U ↔ ∃ A ∈ U, ∀ t ∈ A, Q t := by
  constructor
  · intro large
    refine ⟨(event P defined).val, large, fun t ht => ?_⟩
    let pt : Point := ⟨t, class_mem (event P defined).property ht⟩
    obtain ⟨inside, holds⟩ := (mem_event P defined pt).mp ht
    exact (reads pt inside).mpr holds
  · rintro ⟨A, inU, trueOn⟩
    have sub := (filter.2.1 A inU).1
    have included : A ⊆ (event P defined).val := by
      intro t ht
      have inside := sub t ht
      let pt : Point := ⟨t, class_mem (base_in_class X) inside⟩
      exact (mem_event P defined pt).mpr ⟨inside, (reads pt inside).mp (trueOn t ht)⟩
    exact filter.2.2.2.1 A inU _ included (event_subset P defined) (event P defined).property

private theorem binary_event_defined (g h : Representative X) (R : Point → Point → Prop)
    (defined : ℒₛₑₜ-relation R) : ℒₛₑₜ-predicate fun t => R (g.value t) (h.value t) := by
  letI := g.value_defined
  letI := h.value_defined
  definability

noncomputable def binaryEvent (g h : Representative X) (R : Point → Point → Prop)
    (defined : ℒₛₑₜ-relation R) : Point :=
  event (fun t => R (g.value t) (h.value t)) (binary_event_defined g h R defined)

theorem mem_binaryEvent (g h : Representative X) (R : Point → Point → Prop) (defined : ℒₛₑₜ-relation R) (t : Point) :
    t.val ∈ (binaryEvent g h R defined).val ↔ t.val ∈ X ∧ R (g.value t) (h.value t) :=
  mem_event _ _ t

theorem binaryEvent_subset (g h : Representative X) (R : Point → Point → Prop) (defined : ℒₛₑₜ-relation R) :
    (binaryEvent g h R defined).val ⊆ X :=
  event_subset _ _

omit [Point↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem values_equal (g h : Representative X) (t : Point) (inside : t.val ∈ X) :
    (∃ y, At E g.graph.val t.val y ∧ At E h.graph.val t.val y) ↔ g.value t = h.value t := by
  constructor
  · rintro ⟨y, first, second⟩
    let u : Point := ⟨y, graph_value_in_class g.graph first⟩
    exact ((g.value_at t u inside).mpr first).symm.trans ((h.value_at t u inside).mpr second)
  · intro same
    exact ⟨(g.value t).val, (g.value_at t _ inside).mp rfl, (h.value_at t _ inside).mp same⟩

omit [Point↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem values_member (g h : Representative X) (t : Point) (inside : t.val ∈ X) :
    (∃ x y, At E g.graph.val t.val x ∧ At E h.graph.val t.val y ∧ x ∈ y) ↔ g.value t ∈ h.value t := by
  constructor
  · rintro ⟨x, y, first, second, member⟩
    let u : Point := ⟨x, graph_value_in_class g.graph first⟩
    let v : Point := ⟨y, graph_value_in_class h.graph second⟩
    exact ((g.value_at t u inside).mpr first) ▸ ((h.value_at t v inside).mpr second) ▸ (show u ∈ v from member)
  · intro belongs
    exact ⟨(g.value t).val, (h.value t).val, (g.value_at t _ inside).mp rfl, (h.value_at t _ inside).mp rfl, belongs⟩

theorem ultrapower_equality_event (U : V) (filter : UltrafilterOn X U) (g h : Representative X) :
    ultrapowerEqDef.Evalb ![U, g.graph.val, h.graph.val] ↔
      (binaryEvent g h (fun x y => x = y) (by definability)).val ∈ U := by
  have quantified : ultrapowerEqDef.Evalb ![U, g.graph.val, h.graph.val] ↔
      ∃ A ∈ U, ∀ t ∈ A, ∃ y, At E g.graph.val t y ∧ At E h.graph.val t y := by
    simp [ultrapowerEqDef, at_defines.iff, Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]
  rw [quantified]
  exact (event_large_iff filter _ _ _ (values_equal g h)).symm

theorem ultrapower_membership_event (U : V) (filter : UltrafilterOn X U) (g h : Representative X) :
    ultrapowerMemDef.Evalb ![U, g.graph.val, h.graph.val] ↔
      (binaryEvent g h (fun x y => x ∈ y) (by definability)).val ∈ U := by
  have quantified : ultrapowerMemDef.Evalb ![U, g.graph.val, h.graph.val] ↔
      ∃ A ∈ U, ∀ t ∈ A, ∃ x y, At E g.graph.val t x ∧ At E h.graph.val t y ∧ x ∈ y := by
    simp [ultrapowerMemDef, at_defines.iff, Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]
  rw [quantified]
  exact (event_large_iff filter _ _ _ (values_member g h)).symm

end OpenTuring.Theory.I0.Iteration
