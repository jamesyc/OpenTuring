module
public import OpenTuring.Theory.I0.Iteration.Ultrapower.UltrapowerQuotientSets

public section

open OpenTuring.SetTheory.Classes (RelativeConstructible base_in_class class_mem relativeConstructibleStage relativeConstructible_defines stage_in_class stages_transitive)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (ConstructiblePoint class_set_stage)

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.SetAssignments (at_iff_mem_kpair)

open OpenTuring.SetTheory.RelativeHierarchy

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] {X U : V}
/-- All constructible graphs with the given domain and a bounded range. -/
noncomputable def boundedRepresentatives (X D : V) : V :=
  sep (D ^ X) (RelativeConstructible X) (by
    have constructible := (relativeConstructible_defines (V := V)).to_definable
    definability)

theorem mem_boundedRepresentatives (X D a : V) : a ∈ boundedRepresentatives X D ↔ a ∈ D ^ X ∧ RelativeConstructible X a := by
  simp only [boundedRepresentatives, mem_sep_iff]

variable [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "Point" => ConstructiblePoint X

omit [Point↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem bounded_admissible {D a : V} (member : a ∈ boundedRepresentatives X D) : Admissible X a := by
  obtain ⟨function, known⟩ := (mem_boundedRepresentatives X D a).mp member
  exact (representative_eval X a).mpr ⟨⟨⟨a, known⟩, mem_function_range_of_mem_function function⟩, rfl⟩

/-- Bounded representatives are closed modulo the measure under taking
predecessors. Values off the measured set can be replaced by a fixed
element of the transitive bound. -/
theorem boundedRepresentatives_closed (filter : UltrafilterOn X U) (D defaultValue : Point)
    (transitive : IsTransitive D.val) (inD : defaultValue.val ∈ D.val) :
    ClosedRepresentatives X U (boundedRepresentatives X D.val) := by
  classical
  constructor
  · exact fun _ member => bounded_admissible member
  · intro b hb a admissible predecessor
    obtain ⟨f, rfl⟩ := (representative_eval X a).mp admissible
    obtain ⟨g, rfl⟩ := (representative_eval X b).mp (bounded_admissible hb)
    have gBound := ((mem_boundedRepresentatives X D.val _).mp hb).1
    let selected (t : Point) := if f.value t ∈ D then f.value t else defaultValue
    have all (t : Point) : (selected t).val ∈ D.val := by
      by_cases inside : f.value t ∈ D
      · rw [show selected t = f.value t from ite_eq_left inside]
        exact inside
      · simpa [selected, inside] using inD
    have selectionDefined : ℒₛₑₜ-function₁ selected := by
      letI := f.value_defined
      let test (y t : Point) := (f.value t ∈ D ∧ y = f.value t) ∨ (f.value t ∉ D ∧ y = defaultValue)
      have graph : ℒₛₑₜ-relation test := by unfold test; definability
      exact graph.of_iff fun v => by
        by_cases present : f.value (v 1) ∈ D <;> simp [test, selected, present]
    let r := Representative.ofDefinable selected selectionDefined
    have values : range r.graph.val ⊆ D.val := by
      intro y inRange
      obtain ⟨t, entry⟩ := mem_range_iff.mp inRange
      have tIn := (mem_of_mem_functions r.total entry).1
      let point : Point := ⟨t, class_mem (base_in_class X) tIn⟩
      have yAt := (at_iff_mem_kpair _ t y).mpr entry
      let yPoint : Point := ⟨y, graph_value_in_class r.graph yAt⟩
      have same := (r.value_at point yPoint tIn).mpr yAt
      have comparison := Representative.ofDefinable_value selected selectionDefined point tIn
      have read : y = (selected point).val := congrArg Subtype.val (same.trans comparison)
      exact read.symm ▸ all point
    have rIn : r.graph.val ∈ boundedRepresentatives X D.val := (mem_boundedRepresentatives X D.val _).mpr
      ⟨mem_function_of_mem_function_of_subset r.total values, r.graph.property⟩
    have large : MemberModulo U f g := (quotient_member filter f g).mp ((quotient_member_code filter f g).mp predecessor)
    obtain ⟨A, inU, trueOn⟩ := large
    have related : EqualModulo U f r := by
      refine ⟨A, inU, fun t inA => ?_⟩
      have tIn := (filter.2.1 A inU).1 t.val inA
      have gAt := (g.value_at t (g.value t) tIn).mp rfl
      have within : (g.value t).val ∈ D.val := (mem_of_mem_functions gBound ((at_iff_mem_kpair _ _ _).mp gAt)).2
      have selectedBranch : f.value t ∈ D := transitive.transitive _ within _ (trueOn t inA)
      change f.value t = (Representative.ofDefinable selected selectionDefined).value t
      rw [Representative.ofDefinable_value selected selectionDefined t tIn]
      simp [selected, selectedBranch]
    exact ⟨r.graph.val, rIn, (quotient_equal_code filter f r).mpr ((quotient_equal filter f r).mpr related)⟩

/-- Every single admissible code lies in a predecessor-closed set of
representatives. The range bound is a stage of the constructible class. -/
theorem bounded_predecessor_set (filter : UltrafilterOn X U) {a : V} (good : Admissible X a) :
    ∃ S, a ∈ S ∧ ClosedRepresentatives X U S := by
  obtain ⟨f, rfl⟩ := (representative_eval X a).mp good
  have empty : RelativeConstructible X (∅ : V) := OpenTuring.SetTheory.Classes.ordinal_in_class X (⊥ : Ordinal V)
  obtain ⟨α, found⟩ := class_set_stage (X := X) (A := insert (∅ : V) (range f.graph.val)) fun y hy => by
    rcases mem_insert.mp hy with rfl | val
    · exact empty
    · obtain ⟨t, pair⟩ := mem_range_iff.mp val
      exact graph_value_in_class f.graph ((at_iff_mem_kpair _ t y).mpr pair)
  let D : Point := ⟨relativeConstructibleStage X (α : V), stage_in_class X α⟩
  let zero : Point := ⟨∅, empty⟩
  have bounded : f.graph.val ∈ D.val ^ X := mem_function_of_mem_function_of_subset f.total
    (fun y hy => found y (mem_insert.mpr (.inr hy)))
  exact ⟨boundedRepresentatives X D.val, (mem_boundedRepresentatives _ _ _).mpr ⟨bounded, f.graph.property⟩,
    boundedRepresentatives_closed filter D zero (stages_transitive X α) (found _ (mem_insert.mpr (.inl rfl)))⟩

end OpenTuring.Theory.I0.Iteration
