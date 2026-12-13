/-
Copyright (c) 2026 James Chang

Use of this source code is governed by an MIT-style license that can be
found in the LICENSE file at the root of this repository.

SPDX-License-Identifier: MIT
-/
module
public import Foundation.FirstOrder.SetTheory.ZF.ZF
public import OpenTuring.SetTheory.Choice.DependentChoice

/-! Pointed dependent choice in Foundation ZF models. -/
@[expose] public section

namespace OpenTuring.SetTheory.Choice

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

omit [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem choice_iff_selectors : V↓[ℒₛₑₜ] ⊧ Axiom.choice ↔
    ∀ F : V, ((∀ A ∈ F, IsNonempty A) ∧
      (∀ A ∈ F, ∀ B ∈ F, (∃ p, p ∈ A ∧ p ∈ B) → A = B)) →
      ∃ C : V, ∀ A ∈ F, ∃! p, p ∈ C ∧ p ∈ A := by
  simp [Axiom.choice, models_iff, isNonempty, isNonempty_def, Rew.q_subst,
    Matrix.comp_vecCons', Function.comp_def]

private noncomputable def fiber (r x : V) : V := {p ∈ r ; ∃ y : V, p = ⟨x, y⟩ₖ}

private theorem mem_fiber (r x p : V) : p ∈ fiber r x ↔ p ∈ r ∧ ∃ y : V, p = ⟨x, y⟩ₖ := by
  simp [fiber]

private theorem fiber_definable (r : V) : ℒₛₑₜ-function₁[V] (fiber r) := by
  let spec (A x : V) := ∀ p : V, p ∈ A ↔ p ∈ r ∧ ∃ y : V, p = ⟨x, y⟩ₖ
  have definable : ℒₛₑₜ-relation spec := by unfold spec; definability
  exact definable.of_iff fun v => ⟨fun eq => eq.symm ▸ mem_fiber r (v 1),
    fun h => mem_ext_iff.mpr fun p => (h p).trans (mem_fiber r (v 1) p).symm⟩

/-- The model's choice axiom selects one ordered pair from each nonempty
fiber. The fiber sets are disjoint, even when their ranges overlap. -/
theorem choose_from_fibers (choice : V↓[ℒₛₑₜ] ⊧ Axiom.choice) (r : V) :
    ∃ g, g ⊆ r ∧ ∀ x ∈ domain r, ∃! y, ⟨x, y⟩ₖ ∈ g := by
  classical
  have modelChoice := (choice_iff_selectors (V := V)).mp choice
  let F := repl (fiber r) (fiber_definable r) (domain r)
  have spec (A : V) : A ∈ F ↔ ∃ x ∈ domain r, A = fiber r x := repl_spec _
  have inhabited : ∀ A ∈ F, IsNonempty A := by
    intro A hA
    obtain ⟨x, hx, rfl⟩ := (spec A).mp hA
    obtain ⟨y, edge⟩ := mem_domain_iff.mp hx
    exact ⟨_, (mem_fiber r x _).mpr ⟨edge, y, rfl⟩⟩
  have disjoint : ∀ A ∈ F, ∀ B ∈ F, (∃ p, p ∈ A ∧ p ∈ B) → A = B := by
    rintro A hA B hB ⟨p, inA, inB⟩
    obtain ⟨x, _, rfl⟩ := (spec A).mp hA
    obtain ⟨u, _, rfl⟩ := (spec B).mp hB
    obtain ⟨_, y, pair⟩ := (mem_fiber r x p).mp inA
    obtain ⟨_, v, other⟩ := (mem_fiber r u p).mp inB
    exact congrArg (fiber r) (kpair_inj (pair.symm.trans other)).1
  obtain ⟨C, selected⟩ := modelChoice F ⟨inhabited, disjoint⟩
  let G := r ∩ C
  refine ⟨G, fun p hp => (mem_inter_iff.mp hp).1, fun x hx => ?_⟩
  have present : fiber r x ∈ F := (spec _).mpr ⟨x, hx, rfl⟩
  obtain ⟨p, ⟨inC, hasPair⟩, unique⟩ := selected (fiber r x) present
  obtain ⟨inR, y, rfl⟩ := (mem_fiber r x p).mp hasPair
  refine ⟨y, mem_inter_iff.mpr ⟨inR, inC⟩, fun z hz => ?_⟩
  obtain ⟨zR, zC⟩ := mem_inter_iff.mp hz
  exact (kpair_inj (unique _ ⟨zC, (mem_fiber r x _).mpr ⟨zR, z, rfl⟩⟩)).2

theorem closed_selection_of_choice (choice : V↓[ℒₛₑₜ] ⊧ Axiom.choice) :
    ClosedSelection (fun (r x y : V) => ⟨x, y⟩ₖ ∈ r) := by
  intro r a
  obtain ⟨g, included, choose⟩ := choose_from_fibers choice r
  let D := insert a (domain r ∪ range r)
  refine ⟨g, D, ⟨by simp [D], included⟩, ?_⟩
  rintro x _ ⟨z, edge⟩
  obtain ⟨y, selected, unique⟩ := choose x (mem_domain_of_kpair_mem edge)
  exact ⟨y, by simp [D, mem_range_of_kpair_mem (included _ selected)], selected, unique⟩

theorem pointed_of_choice (choice : V↓[ℒₛₑₜ] ⊧ Axiom.choice) : PointedDC V :=
  pointed_of_closed_selection (closed_selection_of_choice choice)

end OpenTuring.SetTheory.Choice
