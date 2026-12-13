module
public import OpenTuring.SetTheory.Coding.DecodedElementarity
public import OpenTuring.Theory.I0.Iteration.Limit.CarrierDiagramDefinition
public import OpenTuring.Theory.I0.Iteration.InverseReflection.Roots
public import OpenTuring.SetTheory.Choice.DependentChoice

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.Theory.I0.Iteration.InverseReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.SetAssignments (CodedElementary codedElementary_defines at_iff_mem_kpair)
open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevel_mono cumulativeLevelDef cumulativeLevel_defines)
open OpenTuring.SetTheory.Coding.AssignmentCode (Domain)
open OpenTuring.SetTheory.Graphs OpenTuring.Theory.I0.Iteration

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

@[expose] def CriticalFactor (D c k : V) : Prop :=
  IsOrdinal c ∧ k ∈ D ^ D ∧ CodedElementary D k ∧ value k c ≠ c ∧
    (∀ u ∈ c, value k u = u) ∧ ∀ x ∈ cumulativeLevel c, value k x = x

def criticalFactorDef : SetTheorySemisentence 3 :=
  “D c k. !IsOrdinal.dfn c ∧ !OpenTuring.SetTheory.Graphs.functionGraph k D D ∧ !OpenTuring.SetTheory.Coding.SetAssignments.codedElementaryDef D k ∧
    ¬!value.dfn c k c ∧ (∀ u ∈ c, !value.dfn u k u) ∧ ∃ L, !cumulativeLevelDef L c ∧ ∀ x ∈ L, !value.dfn x k x”

theorem criticalFactor_defines : ℒₛₑₜ-relation₃[V] CriticalFactor via criticalFactorDef := .mk fun v => by
  simp [criticalFactorDef,CriticalFactor,IsOrdinal.defined.iff,OpenTuring.SetTheory.Graphs.functionGraph_defines.iff,codedElementary_defines.iff,
    cumulativeLevel_defines.iff,value.defined.iff,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const,eq_comm]

/-- A cutoff strictly below the critical point fixes all subsets of
its rank, including the rank itself. -/
theorem CriticalFactor.fixes_bounded_subsets {D c k a : V} (factor : CriticalFactor D c k)
    (below : a ∈ c) {x : V} (bounded : x ⊆ cumulativeLevel a) : value k x = x := by
  let α := (factor.1.of_mem below).toOrdinal
  have cap : α.succ ≤ factor.1.toOrdinal := Ordinal.subset_succ_iff.mpr below
  have inNext : x ∈ cumulativeLevel α.succ.val := by
    rw [OpenTuring.SetTheory.Rank.level_succ α]
    exact mem_power_iff.mpr bounded
  exact factor.2.2.2.2.2 x (cumulativeLevel_mono cap x inNext)

theorem cut_monotone {cuts : V} (ord : ∀ n ∈ (ω : V), IsOrdinal (znth cuts n))
    (growth : ∀ n ∈ (ω : V), znth cuts n ∈ znth cuts (SetTheory.succ n)) {i : V} (hi : i ∈ (ω : V)) :
    ∀ m ∈ (ω : V), i ⊆ m → znth cuts i ⊆ znth cuts m := by
  apply naturalNumber_induction (fun m => i ⊆ m → znth cuts i ⊆ znth cuts m) (by definability)
  · intro before
    rw [show i = 0 from subset_empty_iff_eq_empty.mp before]
  · intro m hm ih below
    rcases natural_below_successor hi hm below with eq | before
    · rw [eq]
    · exact subset_trans (ih before) ((ord _ (ω_succ_closed hm)).toIsTransitive.transitive _ (growth m hm))

theorem factor_comparisons {D k : V} (fn : k ∈ D ^ D) (elem : CodedElementary D k) (x : V) (hx : x ∈ D) (y : V) (hy : y ∈ D) :
    (x = y ↔ value k x = value k y) ∧ (x ∈ y ↔ value k x ∈ value k y) := by
  let E := fun a b : V => a ∈ b
  let l : Domain E D := ⟨x,hx⟩
  let r : Domain E D := ⟨y,hy⟩
  obtain ⟨f,graph,e⟩ := elem.decoded_elementary
  have atL := (graph.at_iff l _).mp ((at_iff_mem_kpair _ _ _).mpr (function_value_entry fn hx))
  have atR := (graph.at_iff r _).mp ((at_iff_mem_kpair _ _ _).mpr (function_value_entry fn hy))
  have eq := e (.eq 0 1 : OpenTuring.FirstOrder.MembershipFragment.Formula 2) ![l,r]
  have mem := e (.mem 0 1 : OpenTuring.FirstOrder.MembershipFragment.Formula 2) ![l,r]
  change l = r ↔ f l = f r at eq
  change x ∈ y ↔ (f l).val ∈ (f r).val at mem
  rw [atL,atR] at mem
  exact ⟨⟨fun same => same ▸ rfl,fun same => congrArg Subtype.val (eq.mpr (Subtype.ext (atL.trans (same.trans atR.symm))))⟩,mem⟩

end OpenTuring.Theory.I0.Iteration.InverseReflection
