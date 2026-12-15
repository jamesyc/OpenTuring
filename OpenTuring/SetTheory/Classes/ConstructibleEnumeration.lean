module
public import OpenTuring.SetTheory.Classes.Coded.DescribedClassStages
public import OpenTuring.SetTheory.Classes.Coded.NumericalCoverData
public import OpenTuring.SetTheory.Choice.EnumeratedHierarchy
public import OpenTuring.SetTheory.Classes.TransitiveClassStages

/-! Ordinal enumerations of the constructible hierarchy, built from
normalized formula words and internal ordinal recursion in ZF. -/
@[expose] public section

namespace OpenTuring.SetTheory.Classes

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.RelativeHierarchy OpenTuring.SetTheory.Graphs
open OpenTuring.SetTheory.Choice OpenTuring.SetTheory.Coding.FormulaWords

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "Point" => ConstructiblePoint (∅ : V)

theorem constructible_members_earlier (α : Ordinal V) {x y : V}
    (inside : y ∈ relativeConstructibleStage (∅ : V) (α : V)) (member : x ∈ y) :
    ∃ β : Ordinal V, β < α ∧ x ∈ relativeConstructibleStage (∅ : V) (β : V) := by
  by_cases zero : (α : V) = ∅
  · have initial : relativeConstructibleStage (∅ : V) (∅ : V) = ({∅} : V) := by
      rw [stage_zero_of_transitive (inferInstance : IsTransitive (∅ : V))]
      simp
    rw [zero, initial, mem_singleton_iff] at inside
    exact (not_mem_empty (inside ▸ member)).elim
  by_cases next : (α : V) = SetTheory.succ (⋃ˢ (α : V))
  · have ordinal : IsOrdinal (⋃ˢ (α : V)) :=
      IsOrdinal.sUnion fun a ha => α.ordinal.of_mem ha
    let β := ordinal.toOrdinal
    have below : β < α := by
      change (β : V) ∈ (α : V)
      exact next.symm ▸ mem_succ_self (β : V)
    have successor : relativeConstructibleStage (∅ : V) (α : V) =
        definableSubsets (relativeConstructibleStage (∅ : V) (β : V)) :=
      (congrArg (relativeConstructibleStage (∅ : V)) next).trans (stage_successor (∅ : V) β)
    exact ⟨β, below, ((mem_definableSubsets _ _).mp (successor ▸ inside)).1 x member⟩
  · obtain ⟨b, before, present⟩ := (mem_stage_limit (∅ : V) α zero next y).mp inside
    let β := (α.ordinal.of_mem before).toOrdinal
    exact ⟨β, before, (stages_transitive (∅ : V) β).transitive y present x member⟩

section InternalClass

local instance constructibleZF : Point↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := class_zf (∅ : V)

/-- Every state is computed inside the constructible class.  In
particular, its enumeration graph belongs to that class. -/
theorem constructible_hierarchy_with_stages :
    ∃ hierarchy : EnumeratedHierarchy Point, ∀ a : Ordinal Point,
      hierarchy.stage (a : Point) = relativeConstructibleStage (∅ : Point) (a : Point) := by
  obtain ⟨pairs, ct, wc, cw, pairGraph, pairOnto, cTuples, cWords, cOmega⟩ :=
    numerical_cover_data (V := Point)
  let data : Point := ⟨(1 : Point), formulaRecordTuples Point, pairs, ct, wc, cw⟩ₖ
  let initial : Point := ⟨(1 : Point), coverSelfCode (1 : Point)⟩ₖ
  let states := describedCoverAt data initial
  have start : (kpair.π₁ initial).val = relativeConstructibleStage (∅ : V) (∅ : V) := by
    simp only [initial, kpair.π₁_kpair]
    rw [show (1 : Point).val = (1 : V) from TransitiveClass.ofNat_val 1]
    rw [stage_zero_of_transitive (X := (∅ : V)) (inferInstance : IsTransitive (∅ : V))]
    simp [one_def, zero_def]
  have stages (β : Ordinal V) :
      (kpair.π₁ (states (⟨β, ordinal_in_class (∅ : V) β⟩ : Point))).val =
        relativeConstructibleStage (∅ : V) (β : V) :=
    describedCoverAt_stage data initial start β
  have internalStage (α : Ordinal Point) :
      (kpair.π₁ (states (α : Point))).val =
        relativeConstructibleStage (∅ : V) (α : Point).val := by
    let a := ((TransitiveClass.ordinal_iff (α : Point)).mp α.ordinal).toOrdinal
    exact stages a
  refine ⟨{
    state := states
    state_defined := describedCoverAt_defined data initial
    covers := ?_
    transitive := ?_
    monotone := ?_
    membersEarlier := ?_
    exhaustive := ?_
  }, ?_⟩
  · intro α
    exact describedCoverAt_spec one_nonempty pairGraph pairOnto cTuples cWords cOmega
      (by simpa only [initial, kpair.π₁_kpair, kpair.π₂_kpair] using coverSelfCode_spec (1 : Point))
      (fun _ _ hy => descriptors_of_record_tuples (subset_refl _) hy) α
  · intro α
    apply (TransitiveClass.transitive_iff _).mpr
    rw [internalStage α]
    exact stages_transitive (∅ : V)
      ((TransitiveClass.ordinal_iff (α : Point)).mp α.ordinal).toOrdinal
  · intro α β order
    apply (TransitiveClass.subset_iff _ _).mpr
    rw [internalStage α, internalStage β]
    exact stages_subset (∅ : V)
      (show ((TransitiveClass.ordinal_iff (α : Point)).mp α.ordinal).toOrdinal ≤
        ((TransitiveClass.ordinal_iff (β : Point)).mp β.ordinal).toOrdinal from
          (TransitiveClass.subset_iff (α : Point) (β : Point)).mp order)
  · intro α x y present member
    let a := ((TransitiveClass.ordinal_iff (α : Point)).mp α.ordinal).toOrdinal
    have yIn : y.val ∈ relativeConstructibleStage (∅ : V) (a : V) :=
      internalStage α ▸ (show y.val ∈ (kpair.π₁ (states (α : Point))).val from present)
    obtain ⟨b, before, xIn⟩ := constructible_members_earlier a yIn member
    let level : Point := ⟨b, ordinal_in_class (∅ : V) b⟩
    let β := ((TransitiveClass.ordinal_iff level).mpr b.ordinal).toOrdinal
    refine ⟨β, before, ?_⟩
    change x.val ∈ (kpair.π₁ (states (β : Point))).val
    rw [internalStage β]
    exact xIn
  · intro x
    obtain ⟨β, ordinal, member⟩ := x.property
    let level : Point := ⟨β, ordinal_in_class (∅ : V) ordinal.toOrdinal⟩
    let α := ((TransitiveClass.ordinal_iff level).mpr ordinal).toOrdinal
    refine ⟨α, ?_⟩
    change x.val ∈ (kpair.π₁ (states (α : Point))).val
    rw [internalStage α]
    exact member
  · intro a
    apply Subtype.ext
    change (kpair.π₁ (states (a : Point))).val =
      (relativeConstructibleStage (∅ : Point) (a : Point)).val
    have zeroTransitive : IsTransitive (∅ : Point).val := by
      rw [TransitiveClass.empty_val]
      exact inferInstance
    have internal := TransitiveClass.stage_val (∅ : Point) zeroTransitive (a : Point) a.ordinal
    rw [TransitiveClass.empty_val] at internal
    exact (internalStage a).trans internal.symm

/-- The selected hierarchy retains its proved identity with the internal
constructible stages, so order bounds can use that identity. -/
noncomputable def constructibleHierarchy : EnumeratedHierarchy Point :=
  Classical.choose (constructible_hierarchy_with_stages (V := V))

theorem constructibleHierarchy_stage (a : Ordinal Point) :
    (constructibleHierarchy (V := V)).stage (a : Point) =
      relativeConstructibleStage (∅ : Point) (a : Point) :=
  Classical.choose_spec (constructible_hierarchy_with_stages (V := V)) a

theorem constructible_enumerated_hierarchy : Nonempty (EnumeratedHierarchy Point) :=
  ⟨constructibleHierarchy⟩

end InternalClass

/-- Choice in the constructible class follows from the constructed
stage enumerations; it is not inherited or assumed from the ambient
model. -/
theorem constructible_choice : Point↓[ℒₛₑₜ] ⊧ Axiom.choice := by
  letI := class_zf (∅ : V)
  obtain ⟨hierarchy⟩ := constructible_enumerated_hierarchy (V := V)
  exact hierarchy.choice

theorem constructible_zfc : Point↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖 := by
  constructor
  intro sentence member
  rcases member with zf | choice
  · exact (class_zf (∅ : V)).models_set zf
  · change sentence = Axiom.choice at choice
    subst sentence
    exact constructible_choice

end OpenTuring.SetTheory.Classes
