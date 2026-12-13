/-
Copyright (c) 2026 James Chang

Use of this source code is governed by an MIT-style license that can be
found in the LICENSE file at the root of this repository.

SPDX-License-Identifier: MIT
-/
module
public import Foundation.FirstOrder.SetTheory.NaturalNumberRec
public import Foundation.FirstOrder.SetTheory.TransitiveClosure

/-! Transitive containers closed under powersets in ZF models. -/
@[expose] public section

namespace OpenTuring.SetTheory

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory FFL.FirstOrder.SetTheory.Replacement

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def powerBlueprint : NaturalNumberRec.Blueprint 1 where
  zero := “y x. y = x”
  succ := “y prev i x. !power.dfn y prev”

noncomputable def powerIteration : NaturalNumberRec.Construction V powerBlueprint where
  zero := fun v => v 0
  succ := fun _ _ x => ℘ x
  zero_defined := ⟨fun v => by simp [powerBlueprint]⟩
  succ_defined := ⟨fun v => power.defined.eval_iff ![v 0, v 1]⟩

def powerImageBlueprint : Repl.Blueprint 1 where
  graph := powerBlueprint.resultDef

noncomputable def powerImage : Repl.Construction V powerImageBlueprint where
  map := powerIteration.result
  map_defined := powerIteration.result_defined

noncomputable def powerHull (x : V) : V := ⋃ˢ powerImage.result ![x] (ω : V)

theorem mem_powerHull_iff (x z : V) :
    z ∈ powerHull x ↔ ∃ n ∈ (ω : V), z ∈ powerIteration.result ![x] n := by
  unfold powerHull
  simp only [mem_sUnion_iff, Repl.Construction.mem_result]
  constructor
  · rintro ⟨_, ⟨n, hn, rfl⟩, hz⟩
    exact ⟨n, hn, hz⟩
  · rintro ⟨n, hn, hz⟩
    exact ⟨_, ⟨n, hn, rfl⟩, hz⟩

theorem power_transitive {x : V} (hx : IsTransitive x) : IsTransitive (℘ x) := by
  constructor
  intro y hy z hz
  apply mem_power_iff.mpr
  have zy : z ∈ x := mem_power_iff.mp hy z hz
  exact hx.transitive z zy

theorem powerStage_defined (x : V) :
    ℒₛₑₜ-function₁[V] (powerIteration.result ![x]) := by
  let terms : Fin 3 → Semiterm ℒₛₑₜ V 2 := ![#0, #1, &x]
  refine ⟨(Rew.embSubsts terms) ▹ powerBlueprint.resultDef, fun v => ?_⟩
  rw [Semiformula.eval_embSubsts]
  have args : (Semiterm.val (L := ℒₛₑₜ) v id ∘ terms) = ![v 0, v 1, x] := by
    funext i
    have small : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
    rcases small i with rfl | rfl | rfl <;> rfl
  rw [args]
  have one : Fin.succ (0 : Fin 1) = (1 : Fin 2) := by decide
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.vec_single_eq_const, one] using
    powerIteration.result_defined.iff ![v 0, v 1, x]

theorem stage_transitive {x n : V} (hx : IsTransitive x) (hn : n ∈ (ω : V)) :
    IsTransitive (powerIteration.result ![x] n) := by
  apply naturalNumber_induction (fun n => IsTransitive (powerIteration.result ![x] n)) ?_ ?_ ?_ n hn
  · have graph := powerStage_defined x
    definability
  · rw [powerIteration.result_zero]
    exact hx
  · intro k hk ih
    rw [powerIteration.result_succ ![x] hk]
    exact power_transitive ih

theorem powerHull_transitive {x : V} (hx : IsTransitive x) : IsTransitive (powerHull x) := by
  constructor
  intro y hy z hz
  obtain ⟨n, hn, h⟩ := (mem_powerHull_iff x y).mp hy
  exact (mem_powerHull_iff x z).mpr ⟨n, hn, (stage_transitive hx hn).transitive y h z hz⟩

theorem power_mem_hull {x y : V} (hx : IsTransitive x) (hy : y ∈ powerHull x) :
    ℘ y ∈ powerHull x := by
  obtain ⟨n, hn, yn⟩ := (mem_powerHull_iff x y).mp hy
  let stage := powerIteration.result ![x] n
  have subset : ℘ y ⊆ ℘ stage := by
    intro z hz
    apply mem_power_iff.mpr
    intro u hu
    exact (stage_transitive hx hn).transitive y yn u ((mem_power_iff.mp hz) u hu)
  have mem : ℘ y ∈ ℘ (℘ stage) := mem_power_iff.mpr subset
  refine (mem_powerHull_iff x _).mpr ⟨succ (succ n), ω_succ_closed (ω_succ_closed hn), ?_⟩
  rw [powerIteration.result_succ ![x] (ω_succ_closed hn), powerIteration.result_succ ![x] hn]
  exact mem

theorem powerHull_container (p : V) :
    ∃ d : V, p ∈ d ∧ ∀ y ∈ d,
      (∃ w ∈ d, ∀ z, z ⊆ y → z ∈ w) ∧
        y ⊆ d := by
  let trans := TransitiveClosure.transClosure ({p} : V)
  have htrans : IsTransitive trans := inferInstance
  have seed : p ∈ trans := TransitiveClosure.self_subset_transClosure p (by simp)
  let d := powerHull trans
  have belongs : p ∈ d := (mem_powerHull_iff trans p).mpr
    ⟨0, zero_mem_ω, powerIteration.result_zero ![trans] ▸ seed⟩
  refine ⟨d, belongs, fun y hy => ⟨?_, (powerHull_transitive htrans).transitive y hy⟩⟩
  exact ⟨℘ y, power_mem_hull htrans hy, fun z hz => mem_power_iff.mpr hz⟩

end OpenTuring.SetTheory
