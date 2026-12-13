module
public import OpenTuring.SetTheory.Rank.FoundationSyntax
public import OpenTuring.SetTheory.Recursion.FoundationSemantics

/-! The cumulative hierarchy in a Foundation model of ZF. -/
@[expose] public section

namespace OpenTuring.SetTheory.Rank

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory FFL.FirstOrder.SetTheory.Replacement
open OpenTuring.SetTheory.Recursion

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def levelStep (f : V) : V :=
  ⋃ˢ repl (fun x : V => ℘ x) (by definability) (range f)

theorem levelStep_defined : ℒₛₑₜ-function₁[V] (levelStep : V → V) := by
  unfold levelStep
  definability

noncomputable def cumulativeLevel (a : V) : V :=
  transfiniteRec levelStep levelStep_defined a

@[definability] theorem cumulativeLevel_defined : ℒₛₑₜ-function₁[V] (cumulativeLevel : V → V) :=
  transfiniteRec_definable levelStep_defined

theorem mem_cumulativeLevel {z : V} (a : Ordinal V) :
    z ∈ cumulativeLevel (a : V) ↔ ∃ b ∈ (a : V), z ⊆ cumulativeLevel b := by
  unfold cumulativeLevel
  rw [transfiniteRec_spec levelStep levelStep_defined a]
  unfold levelStep
  simp only [mem_sUnion_iff, repl_spec, mem_range_iff]
  constructor
  · rintro ⟨w, ⟨r, ⟨u, b, hba, eq⟩, rfl⟩, hz⟩
    have value := kpair_inj eq
    rw [value.2] at hz
    exact ⟨b, hba, mem_power_iff.mp hz⟩
  · rintro ⟨b, hb, hz⟩
    refine ⟨_, ⟨_, ⟨b, b, hb, rfl⟩, rfl⟩, mem_power_iff.mpr hz⟩

theorem cumulativeLevel_mono {a b : Ordinal V} (le : a ≤ b) :
    cumulativeLevel (a : V) ⊆ cumulativeLevel (b : V) := by
  intro z mem
  obtain ⟨c, hc, hz⟩ := (mem_cumulativeLevel a).mp mem
  exact (mem_cumulativeLevel b).mpr ⟨c, le c hc, hz⟩

theorem levelStep_defines :
    DefinedFunction (fun v : Fin 1 → V => levelStep (v 0)) levelStepDef := by
  refine .mk fun v => ?_
  have membership (z f : V) : z ∈ levelStep f ↔ ∃ a ∈ range f, z ⊆ a := by
    simp only [levelStep, mem_sUnion_iff, repl_spec]
    exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, hz⟩ => ⟨a, ha, mem_power_iff.mp hz⟩,
      fun ⟨a, ha, hz⟩ => ⟨℘ a, ⟨a, ha, rfl⟩, mem_power_iff.mpr hz⟩⟩
  simp [levelStepDef, range.defined.iff]
  change _ ↔ v 0 = levelStep (v 1)
  rw [mem_ext_iff]
  simp [membership]

private noncomputable def cumulativeLevelConstruction : Construction V cumulativeLevelBlueprint where
  map := fun _ => levelStep
  map_defined := levelStep_defines

theorem cumulativeLevel_defines :
    DefinedFunction (fun v : Fin 1 → V => cumulativeLevel (v 0)) cumulativeLevelDef :=
  .mk fun v => (cumulativeLevelConstruction (V := V)).result_defined_iff v

theorem level_transitive (α : Ordinal V) : IsTransitive (cumulativeLevel (α : V)) := by
  let : IsOrdinal (α : V) := α.ordinal
  constructor
  intro x hx y hy
  obtain ⟨β, below, bound⟩ := (mem_cumulativeLevel α).mp hx
  have ordinal := IsOrdinal.of_mem below
  have smaller : ordinal.toOrdinal < α := below
  exact cumulativeLevel_mono (le_of_lt smaller) y (bound y hy)

/-- Each ordinal is contained in its cumulative level. The induction is
internal to the model, including for externally nonstandard ordinals. -/
theorem ordinal_subset_level (α : Ordinal V) : (α : V) ⊆ cumulativeLevel (α : V) := by
  let P (a : V) := a ⊆ cumulativeLevel a
  have defined : ℒₛₑₜ-predicate[V] P := by
    unfold P
    have level := cumulativeLevel_defined (V := V)
    definability
  refine transfinite_induction P defined ?_ α
  intro a previous x before
  exact (mem_cumulativeLevel a).mpr ⟨x, before, previous (IsOrdinal.of_mem before).toOrdinal before⟩

theorem ordinal_mem_level_iff (a b : Ordinal V) : (a : V) ∈ cumulativeLevel (b : V) ↔ a < b := by
  let P (x : V) := x ∉ cumulativeLevel x
  have defined : ℒₛₑₜ-predicate[V] P := by
    have level := cumulativeLevel_defined (V := V)
    unfold P
    definability
  have excluded : ∀ α : Ordinal V, (α : V) ∉ cumulativeLevel (α : V) := by
    apply transfinite_induction P defined
    intro α earlier h
    obtain ⟨β, bound, sub⟩ := (mem_cumulativeLevel α).mp h
    exact earlier (IsOrdinal.of_mem bound).toOrdinal bound (sub β bound)
  constructor
  · intro inside
    by_contra late
    apply excluded b
    rcases lt_or_eq_of_le (le_of_not_gt late) with before | same
    · exact (level_transitive b).transitive (a : V) inside (b : V) before
    · exact (congrArg Ordinal.val same).symm ▸ inside
  · exact ordinal_subset_level b (a : V)

theorem level_succ (α : Ordinal V) : cumulativeLevel (α.succ : V) = ℘ (cumulativeLevel (α : V)) := by
  apply mem_ext_iff.mpr
  intro x
  rw [mem_cumulativeLevel α.succ, mem_power_iff]
  constructor
  · rintro ⟨β, below, sub⟩
    have ordinal := IsOrdinal.of_mem below
    have le : ordinal.toOrdinal ≤ α := by
      rcases mem_succ_iff.mp below with same | lt
      · exact (Ordinal.ext_iff.mpr same).le
      · exact le_of_lt (show ordinal.toOrdinal < α from lt)
    exact fun y hy => cumulativeLevel_mono le y (sub y hy)
  · intro sub
    exact ⟨α, mem_succ_self (α : V), sub⟩


/-- The bottom cumulative level has no members. -/
theorem level_zero : cumulativeLevel (0 : V) = ∅ := by
  apply mem_ext_iff.mpr
  intro x
  change x ∈ cumulativeLevel ((⊥ : Ordinal V) : V) ↔ x ∈ (∅ : V)
  rw [mem_cumulativeLevel]
  simp

/-- Each earlier cumulative level is itself in a later level. -/
theorem level_in_level (α : Ordinal V) {β : V} (below : β ∈ (α : V)) :
    cumulativeLevel β ∈ cumulativeLevel (α : V) :=
  (mem_cumulativeLevel α).mpr ⟨β, below, subset_refl _⟩

end OpenTuring.SetTheory.Rank
