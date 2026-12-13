module
public import OpenTuring.Theory.I0.Iteration.Ultrapower.ClassMap
public import OpenTuring.Theory.I0.Iteration.Hulls.CanonicalStageInputs
public import OpenTuring.Theory.I0.Iteration.Hulls.FixedHullClass

public section


open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint class_zf TransitiveClass)

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.RelativeHierarchy

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private def chartAddress (C x a i : V) : Prop :=
  IsOrdinal a ∧ IsOrdinal i ∧ ∃ c ∈ C, CanonicalStageRead C a c i x

private def chartAddressDef : SetTheorySemisentence 4 :=
  “C x a i. !IsOrdinal.dfn a ∧ !IsOrdinal.dfn i ∧ ∃ c ∈ C, !canonicalStageReadDef C a c i x”

private theorem chartAddress_defines : ℒₛₑₜ-relation₄[V] chartAddress via chartAddressDef :=
  .mk fun v => by simp [chartAddressDef, chartAddress, IsOrdinal.defined.iff, canonicalStageRead_defines.iff,
    Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

private def leastChartAddress (C x a i : V) : Prop :=
  chartAddress C x a i ∧ (∀ b ∈ a, ∀ j, ¬chartAddress C x b j) ∧ ∀ j ∈ i, ¬chartAddress C x a j

private def leastChartAddressDef : SetTheorySemisentence 4 :=
  “C x a i. !chartAddressDef C x a i ∧ (∀ b ∈ a, ∀ j, ¬!chartAddressDef C x b j) ∧ ∀ j ∈ i, ¬!chartAddressDef C x a j”

private theorem leastChartAddress_defines : ℒₛₑₜ-relation₄[V] leastChartAddress via leastChartAddressDef :=
  .mk fun v => by simp [leastChartAddressDef, leastChartAddress, chartAddress_defines.iff,
    Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

private theorem leastChartAddress_unique {C x a i b j : V} (left : leastChartAddress C x a i)
    (right : leastChartAddress C x b j) : a = b ∧ i = j := by
  have same : a = b := by
    rcases lt_trichotomy left.1.1.toOrdinal right.1.1.toOrdinal with before | equal | after
    · exact (right.2.1 a before i left.1).elim
    · exact congrArg Ordinal.val equal
    · exact (left.2.1 b after j right.1).elim
  subst b
  refine ⟨rfl, ?_⟩
  rcases lt_trichotomy left.1.2.1.toOrdinal right.1.2.1.toOrdinal with before | equal | after
  · exact (right.2.2 i before left.1).elim
  · exact congrArg Ordinal.val equal
  · exact (left.2.2 j after right.1).elim

/-- The ordinal coordinates of the least address depend on the point
and carrier. If every iterate fixes the point, they fix both coordinates. -/
theorem Witness.fixed_point_has_fixed_chart_address {height κ W X U graph history : V}
    (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal)
    (states : ∀ n ∈ (ω : V), IterationState height W X (znth history n)) (x : ConstructiblePoint X)
    (fixed : FixedByIteration X history x.val) :
    letI := class_zf X
    ∃ a i c : ConstructiblePoint X, c ∈ basePoint X ∧ CommonFixedOrdinal X history a.val ∧
      CommonFixedOrdinal X history i.val ∧ CanonicalStageRead (basePoint X) a c i x := by
  letI := class_zf X
  let Point := ConstructiblePoint X
  let C := basePoint X
  let Candidate (a : Point) := ∃ i, chartAddress C x a i
  have defCandidate : ℒₛₑₜ-predicate[Point] Candidate := by
    letI := (chartAddress_defines (V := Point)).to_definable
    exact Definable.exs (R := fun v i => chartAddress C x (v 0) i)
      (DefinableRel₄.comp (P := chartAddress) (DefinableFunction.const C) (DefinableFunction.const x)
        (DefinableFunction.projection 1) (DefinableFunction.projection 0))
  obtain ⟨a, i, ha, hi, c, into, reads, _⟩ := w.constructible_elements_defined_by_ordinals closed x
  obtain ⟨α, possible, minStage⟩ := exists_minimal Candidate defCandidate ⟨ha.toOrdinal, i, ha, hi, c, into, reads⟩
  let Slot (i : Point) := chartAddress C x α.val i
  have defSlot : ℒₛₑₜ-predicate[Point] Slot := by
    letI := (chartAddress_defines (V := Point)).to_definable
    exact DefinableRel₄.comp (P := chartAddress) (DefinableFunction.const C) (DefinableFunction.const x)
      (DefinableFunction.const α.val) (DefinableFunction.projection 0)
  obtain ⟨i', atI⟩ := possible
  obtain ⟨ι, atSlot, minSlot⟩ := exists_minimal Slot defSlot ⟨atI.2.1.toOrdinal, atI⟩
  have least : leastChartAddress C x α.val ι.val :=
    ⟨atSlot, fun b hb j h => not_lt_of_ge (minStage (IsOrdinal.of_mem hb).toOrdinal ⟨j,h⟩) hb,
      fun j hj h => not_lt_of_ge (minSlot (IsOrdinal.of_mem hj).toOrdinal h) hj⟩
  obtain ⟨c', hc', atAddress⟩ := atSlot.2.2
  have fixedBoth (n : V) (hn : n ∈ (ω : V)) :
      MapAt X (kpair.π₁ (znth history n)) α.val.val α.val.val ∧ MapAt X (kpair.π₁ (znth history n)) ι.val.val ι.val.val := by
    obtain ⟨_, state⟩ := (states n hn).2
    have atX : state.classMap x = x := Subtype.ext (state.classMap_value x x.val (fixed n hn))
    have moved := (SetTheoryMap.relation state.classMap_elementary leastChartAddress_defines ![C,x,α.val,ι.val]).mp least
    change leastChartAddress (state.classMap C) (state.classMap x) (state.classMap α.val) (state.classMap ι.val) at moved
    rw [state.classMap_carrier, atX] at moved
    obtain ⟨left,right⟩ := leastChartAddress_unique moved least
    exact ⟨by simpa only [left] using state.classMap_at α.val, by simpa only [right] using state.classMap_at ι.val⟩
  exact ⟨α.val,ι.val,c',hc', ⟨(TransitiveClass.ordinal_iff α.val).mp α.ordinal, fun n hn => (fixedBoth n hn).1⟩,
    ⟨(TransitiveClass.ordinal_iff ι.val).mp ι.ordinal, fun n hn => (fixedBoth n hn).2⟩, atAddress⟩

end OpenTuring.Theory.I0.Iteration
