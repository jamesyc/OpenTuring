/-
Copyright (c) 2026 James Chang

Use of this source code is governed by an MIT-style license that can be
found in the LICENSE file at the root of this repository.

SPDX-License-Identifier: MIT
-/
module
public import OpenTuring.SetTheory.Rank.FoundationSemantics

/-! A cumulative level can be identified from a family satisfying the
power-set union equations on each of its stages. -/
@[expose] public section

namespace OpenTuring.SetTheory.Rank

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V]

def StageClosure (L a : V) : Prop := ∀ x ∈ a, ∃ b ∈ L, x ⊆ b ∧ ∀ y, y ⊆ b → y ∈ a

/-- An explicit membership equation for the union of the power sets of
the earlier stages belonging to `a`. -/
def StageEquation (L a : V) : Prop := ∀ x, x ∈ a ↔ ∃ b ∈ L, b ∈ a ∧ x ⊆ b

theorem stageClosure_iff_equation (L a : V) : StageClosure L a ↔ StageEquation L a := by
  constructor
  · intro fused x
    constructor
    · intro hx
      obtain ⟨b, inL, bound, covered⟩ := fused x hx
      exact ⟨b, inL, covered b (fun _ h => h), bound⟩
    · rintro ⟨b, _, inside, bound⟩
      obtain ⟨c, _, large, covered⟩ := fused b inside
      exact covered x fun z hz => large z (bound z hz)
  · intro equation x inside
    obtain ⟨b, inL, inA, bound⟩ := (equation x).mp inside
    exact ⟨b, inL, bound, fun y sub => (equation y).mpr ⟨b, inL, inA, sub⟩⟩

variable [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def IsLevel (a : V) : Prop := ∃ α : V, IsOrdinal α ∧ a = cumulativeLevel α

private def LeastHeight (a α : V) : Prop :=
  IsOrdinal α ∧ a = cumulativeLevel α ∧
    ∀ β, IsOrdinal β → a = cumulativeLevel β → α ⊆ β

private theorem leastHeight_definable : ℒₛₑₜ-relation[V] (LeastHeight : V → V → Prop) := by
  unfold LeastHeight
  have level := cumulativeLevel_defined (V := V)
  definability

private theorem leastHeight_exists {a : V} (level : IsLevel a) : ∃! α, LeastHeight a α := by
  have definable : ℒₛₑₜ-predicate[V] (fun α : V => a = cumulativeLevel α) := by
    have graph := cumulativeLevel_defined (V := V)
    definability
  obtain ⟨α, ordinal, same⟩ := level
  obtain ⟨β, represents, least⟩ := exists_minimal (fun γ : V => a = cumulativeLevel γ) definable
    ⟨ordinal.toOrdinal, same⟩
  have spec : LeastHeight a β := ⟨β.ordinal, represents, fun γ ord eq => least ord.toOrdinal eq⟩
  refine ⟨β, spec, fun γ other => mem_ext_iff.mpr fun z => ?_⟩
  exact ⟨other.2.2 β β.ordinal represents z, spec.2.2 γ other.1 other.2.1 z⟩

private theorem assemble_level {L a : V} (eq : StageEquation L a)
    (lower : ∀ b ∈ L ∩ a, IsLevel b) : IsLevel a := by
  obtain ⟨heights, spec⟩ := replacement_rel_exists_of_mem_existsUnique (L ∩ a)
    LeastHeight (fun b hb => leastHeight_exists (lower b hb)) leastHeight_definable
  have ordinal (α : V) (h : α ∈ heights) : IsOrdinal α := by
    obtain ⟨b, _, witness⟩ := (spec α).mp h
    exact witness.1
  let successors := repl SetTheory.succ (by definability) heights
  have members (z : V) : z ∈ successors ↔ ∃ α ∈ heights, z = SetTheory.succ α := by
    exact repl_spec _
  let height : V := ⋃ˢ successors
  have heightOrd : IsOrdinal height := IsOrdinal.sUnion fun s hs => by
    obtain ⟨α, present, rfl⟩ := (members s).mp hs
    letI : IsOrdinal α := ordinal α present
    exact IsOrdinal.succ
  refine ⟨height, heightOrd, mem_ext_iff.mpr fun x => ?_⟩
  have levels : x ∈ cumulativeLevel height ↔ ∃ b ∈ height, x ⊆ cumulativeLevel b :=
    mem_cumulativeLevel heightOrd.toOrdinal
  rw [eq x, levels]
  constructor
  · rintro ⟨b, bL, ba, bounded⟩
    have both := mem_inter_iff.mpr ⟨bL, ba⟩
    obtain ⟨α, witness, _⟩ := leastHeight_exists (lower b both)
    have present : α ∈ heights := (spec α).mpr ⟨b, both, witness⟩
    have before : α ∈ height := mem_sUnion_iff.mpr
      ⟨SetTheory.succ α, (members _).mpr ⟨α, present, rfl⟩, mem_succ_self α⟩
    exact ⟨α, before, witness.2.1 ▸ bounded⟩
  · rintro ⟨γ, below, bounded⟩
    obtain ⟨s, ss, gs⟩ := mem_sUnion_iff.mp below
    obtain ⟨α, present, rfl⟩ := (members s).mp ss
    obtain ⟨b, both, witness⟩ := (spec α).mp present
    have γOrd := IsOrdinal.of_mem below
    have le : γOrd.toOrdinal ≤ witness.1.toOrdinal := by
      rcases mem_succ_iff.mp gs with same | gt
      · exact fun z hz => same ▸ hz
      · exact witness.1.toIsTransitive.transitive γ gt
    have sub : x ⊆ cumulativeLevel α := fun z hz => cumulativeLevel_mono le z (bounded z hz)
    exact ⟨b, (mem_inter_iff.mp both).1, (mem_inter_iff.mp both).2, witness.2.1.symm ▸ sub⟩

/-- In a ZF model the stage clause forces every represented stage to be
one of the model's cumulative levels. -/
theorem stages_are_levels {L : V} (stages : ∀ a ∈ L, StageEquation L a) : ∀ a ∈ L, IsLevel a := by
  intro a present
  by_contra missing
  have defLevel : ℒₛₑₜ-predicate[V] (IsLevel : V → Prop) := by
    unfold IsLevel
    have level := cumulativeLevel_defined (V := V)
    definability
  obtain ⟨bad, spec⟩ := separation_exists L (fun b => ¬IsLevel b) (by definability)
  have : IsNonempty bad := ⟨a, (spec a).mpr ⟨present, missing⟩⟩
  obtain ⟨m, hm, least⟩ := foundation bad
  obtain ⟨inside, notLevel⟩ := (spec m).mp hm
  refine notLevel (assemble_level (stages m inside) fun b hb => ?_)
  obtain ⟨bL, bm⟩ := mem_inter_iff.mp hb
  by_contra missingB
  exact least b ((spec b).mpr ⟨bL, missingB⟩) bm

end OpenTuring.SetTheory.Rank
