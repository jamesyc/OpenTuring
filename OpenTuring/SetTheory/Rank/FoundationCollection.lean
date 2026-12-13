/-
Copyright (c) 2026 James Chang

Use of this source code is governed by an MIT-style license that can be
found in the LICENSE file at the root of this repository.

SPDX-License-Identifier: MIT
-/
module
public import OpenTuring.SetTheory.Rank.FoundationSemantics
public import Foundation.FirstOrder.SetTheory.TransitiveClosure

/-! Rank bounds and bounded collection for definable relations in ZF models. -/
@[expose] public section

namespace OpenTuring.SetTheory.Rank

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory FFL.FirstOrder.SetTheory.Replacement

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Bounded collection for every first-order definable binary relation. -/
def BoundedCollection : Prop :=
  ∀ (R : V → V → Prop), (ℒₛₑₜ-relation R) → ∀ A : V, ∃ C : V,
    ∀ x ∈ A, (∃ y, R x y) → ∃ y ∈ C, R x y

attribute [local irreducible] cumulativeLevel

private def WitnessLevel (R : V → V → Prop) (x a : V) : Prop :=
  ∃ y ∈ cumulativeLevel a, R x y

private def LeastLevel (R : V → V → Prop) (x a : V) : Prop :=
  IsOrdinal a ∧ WitnessLevel R x a ∧
    ∀ b, IsOrdinal b → WitnessLevel R x b → a ⊆ b

private theorem witnessLevel_defined (R : V → V → Prop) (defR : ℒₛₑₜ-relation R) (x : V) :
    ℒₛₑₜ-predicate (WitnessLevel R x) := by
  unfold WitnessLevel
  have levels := cumulativeLevel_defined (V := V)
  definability

private theorem leastLevel_defined (R : V → V → Prop) (defR : ℒₛₑₜ-relation R) :
    ℒₛₑₜ-relation (LeastLevel R) := by
  unfold LeastLevel WitnessLevel
  have levels := cumulativeLevel_defined (V := V)
  definability

private theorem leastLevel_unique {R : V → V → Prop} {x : V}
    (defR : ℒₛₑₜ-relation R) (small : ∃ a : Ordinal V, WitnessLevel R x a) :
    ∃! a : V, LeastLevel R x a := by
  obtain ⟨a, yes, least⟩ := exists_minimal (WitnessLevel R x) (witnessLevel_defined R defR x) small
  have best : LeastLevel R x a :=
    ⟨a.ordinal, yes, fun b ordinal known => least ordinal.toOrdinal known⟩
  refine ⟨a, best, fun b other => ?_⟩
  exact mem_ext_iff.mpr fun y => ⟨other.2.2 a a.ordinal yes y, best.2.2 b other.1 other.2.1 y⟩

/-- Once a witness for each input occurs in some level, a common level
bounds all of those witnesses. -/
private theorem witnessLevel_bounded (R : V → V → Prop) (defR : ℒₛₑₜ-relation R) (A : V)
    (small : ∀ x ∈ A, ∃ a : Ordinal V, WitnessLevel R x a) :
    ∃ a : Ordinal V, ∀ x ∈ A, WitnessLevel R x a := by
  obtain ⟨ranks, spec⟩ := replacement_rel_exists_of_mem_existsUnique A
    (LeastLevel R) (fun x hx => leastLevel_unique defR (small x hx)) (leastLevel_defined R defR)
  have ranges (b : V) (hb : b ∈ ranks) : IsOrdinal b := by
    obtain ⟨x, _, least⟩ := (spec b).mp hb
    exact least.1
  let a : Ordinal V := (IsOrdinal.sUnion ranges).toOrdinal
  refine ⟨a, fun x hx => ?_⟩
  obtain ⟨b, least, _⟩ := leastLevel_unique defR (small x hx)
  have ranksMem : b ∈ ranks := (spec b).mpr ⟨x, hx, least⟩
  have below : least.1.toOrdinal ≤ a := subset_sUnion_of_mem ranksMem
  obtain ⟨y, found, relation⟩ := least.2.1
  exact ⟨y, cumulativeLevel_mono below y found, relation⟩

private def HasLevel (z : V) : Prop := ∃ a : Ordinal V, z ∈ cumulativeLevel (a : V)

private theorem hasLevel_defined : ℒₛₑₜ-predicate[V] (HasLevel : V → Prop) := by
  have found : ℒₛₑₜ-predicate (fun z : V => ∃ a : V, IsOrdinal a ∧ z ∈ cumulativeLevel a) := by
    have levels := cumulativeLevel_defined (V := V)
    definability
  exact found.of_iff fun z => ⟨fun ⟨a, mem⟩ => ⟨a, a.ordinal, mem⟩,
    fun ⟨a, ordinal, mem⟩ => ⟨ordinal.toOrdinal, mem⟩⟩

theorem cumulativeLevel_covers (z : V) : ∃ a : Ordinal V, z ∈ cumulativeLevel (a : V) := by
  change HasLevel z
  by_contra missing
  let T := TransitiveClosure.transClosure ({z} : V)
  let bad := sep T (fun z => ¬HasLevel z) (by
    have defined := hasLevel_defined (V := V)
    definability)
  have zIn : z ∈ T := TransitiveClosure.self_subset_transClosure z (by simp)
  let : IsNonempty bad := ⟨⟨z, mem_sep_iff.mpr ⟨zIn, missing⟩⟩⟩
  obtain ⟨w, badMem, minimal⟩ := FFL.FirstOrder.SetTheory.foundation bad
  have current : w ∈ T ∧ ¬HasLevel w := mem_sep_iff.mp badMem
  have localCover (x : V) (hx : x ∈ w) : HasLevel x := by
    by_contra none
    have transitive : IsTransitive T := inferInstance
    have member : x ∈ bad := mem_sep_iff.mpr ⟨transitive.transitive w current.1 x hx, none⟩
    exact minimal x member hx
  obtain ⟨alpha, level⟩ := witnessLevel_bounded (fun (x y : V) => x = y) (by definability) w
    (fun x hx => by
      obtain ⟨a, mem⟩ := localCover x hx
      exact ⟨a, x, mem, rfl⟩)
  have below : w ⊆ cumulativeLevel alpha := by
    intro x hx
    obtain ⟨_, member, rfl⟩ := level x hx
    exact member
  have next : (alpha : V) ∈ (alpha.succ : V) := by
    change alpha < alpha.succ
    simp
  exact current.2 ⟨alpha.succ, (mem_cumulativeLevel alpha.succ).mpr ⟨alpha, next, below⟩⟩

theorem boundedCollection_of_zf : BoundedCollection (V := V) := by
  intro R defR A
  let definedInputs := sep A (fun x => ∃ y, R x y) (by definability)
  have small (x : V) (hx : x ∈ definedInputs) : ∃ a : Ordinal V, WitnessLevel R x a := by
    obtain ⟨_, y, rel⟩ := mem_sep_iff.mp hx
    obtain ⟨a, mem⟩ := cumulativeLevel_covers y
    exact ⟨a, y, mem, rel⟩
  obtain ⟨a, bounded⟩ := witnessLevel_bounded R defR definedInputs small
  exact ⟨cumulativeLevel a, fun x hx has => bounded x (mem_sep_iff.mpr ⟨hx, has⟩)⟩

theorem collection_global (collect : BoundedCollection (V := V))
    (R : V → V → Prop) (definable : ℒₛₑₜ-relation R) (A : V) :
    ∃ C : V, (∀ x y, x ∈ A → R x y → ∃ z, R x z ∧ z ∈ C) ∧
      (∀ y, y ∈ C → ∃ x, R x y) := by
  obtain ⟨bound, hb⟩ := collect R definable A
  let P : V → Prop := fun y => ∃ x ∈ A, R x y
  have hP : ℒₛₑₜ-predicate P := by unfold P; definability
  let C := sep bound P hP
  have members (y : V) : y ∈ C ↔ y ∈ bound ∧ P y := mem_sep_iff
  refine ⟨C, ?_, fun y hy => ?_⟩
  · intro x y hx hxy
    obtain ⟨z, hz, rz⟩ := hb x hx ⟨y, hxy⟩
    exact ⟨z, rz, (members z).mpr ⟨hz, x, hx, rz⟩⟩
  · obtain ⟨x, _, h⟩ := (members y).mp hy |>.2
    exact ⟨x, h⟩

end OpenTuring.SetTheory.Rank
