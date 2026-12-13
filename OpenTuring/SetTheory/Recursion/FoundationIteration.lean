/-
Copyright (c) 2026 James Chang

Use of this source code is governed by an MIT-style license that can be
found in the LICENSE file at the root of this repository.

SPDX-License-Identifier: MIT
-/
module
public import OpenTuring.SetTheory.Recursion.FoundationSemantics
public import Foundation.FirstOrder.SetTheory.Recursion

@[expose] public section
namespace OpenTuring.SetTheory.Recursion

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Iterate a definable operation along the model's natural numbers by
applying Foundation's recursion theorem to its history. -/
theorem definable_iteration (seed : V) (f : V → V) (defined : ℒₛₑₜ-function₁[V] f) :
    ∃ r : V → V, (ℒₛₑₜ-function₁[V] r) ∧ r 0 = seed ∧
      ∀ n ∈ (ω : V), r (SetTheory.succ n) = f (r n) := by
  classical
  let step (history : V) : V := if lh history = ∅ then seed else f (znth history (⋃ˢ lh history))
  have stepDef : ℒₛₑₜ-function₁[V] step := by
    let := defined
    let graph (y h : V) := (lh h = ∅ ∧ y = seed) ∨ (lh h ≠ ∅ ∧ y = f (znth h (⋃ˢ lh h)))
    have legal : ℒₛₑₜ-relation[V] graph := by unfold graph; definability
    exact legal.of_iff fun v => by
      by_cases zero : lh (v 1) = ∅
      · simp [step, graph, zero]
      · have inhabited := ne_empty_iff_isNonempty.mp zero
        simp [step, graph, zero, inhabited]
  obtain ⟨graph, attempt, length⟩ := Replacement.attempt_function_exists step stepDef (Ordinal.ω (V := V))
  have read (n : V) (hn : n ∈ (ω : V)) : znth graph n = step (graph ↾ n) :=
    (attempt.2 n (length.symm ▸ hn) _).mp (attempt.1.znth (length.symm ▸ hn))
  refine ⟨znth graph, by definability, ?_, fun n hn => ?_⟩
  · rw [read 0 zero_mem_ω]
    simp [step, zero_def]
  · have next := ω_succ_closed hn
    let : IsOrdinal n := IsOrdinal.nat hn
    let : IsOrdinal (SetTheory.succ n) := IsOrdinal.nat next
    have subset : SetTheory.succ n ⊆ lh graph := length.symm ▸ IsTransitive.ω.transitive _ next
    have current : znth (graph ↾ (SetTheory.succ n)) n = znth graph n :=
      (attempt.1.restrict subset).znth_eq_of_mem
        (kpair_mem_restrict_iff.mpr ⟨attempt.1.znth (length.symm ▸ hn), mem_succ_self n⟩)
    have nonzero : SetTheory.succ n ≠ ∅ := fun eq => not_mem_empty (eq ▸ mem_succ_self n)
    rw [read _ next]
    simp [step, attempt.1.lh_restrict subset, nonzero, union_successor (IsOrdinal.nat hn), current]

end OpenTuring.SetTheory.Recursion
