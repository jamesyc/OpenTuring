module
public import Foundation.FirstOrder.SetTheory.BST.BST
public import Foundation.FirstOrder.SetTheory.Basic.Model
public import Foundation.FirstOrder.SetTheory.Ordinal
public import Foundation.FirstOrder.SetTheory.Z.Z
public import OpenTuring.SetTheory.Rank.FoundationCollection
public import OpenTuring.SetTheory.Coding.FoundationOperations
public import OpenTuring.SetTheory.Rank.CodedFiniteTraces
public import OpenTuring.SetTheory.Rank.CodedFiniteFixes
public import OpenTuring.SetTheory.Rank.CodedLevels
public import OpenTuring.SetTheory.Rank.CodedWitness
public import Init.Core
public import Init.Data.Function
public import Init.Prelude
public import Mathlib.Order.Defs.LinearOrder
public import Mathlib.Tactic.FinCases
public import OpenTuring.SetTheory.Rank.FoundationSemantics

@[expose] public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
namespace OpenTuring.SetTheory.RankStatement
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.AssignmentCode
open OpenTuring.SetTheory.Rank (level_zero cumulativeLevel cumulativeLevel_mono)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "E" => (fun (x y : V) => x ∈ y)
local notation "Point" => Domain E

private theorem mem_one_iff {z : V} : z ∈ (1 : V) ↔ z = 0 := by
  rw [SetTheory.one_def, mem_singleton_iff]

private theorem level_one : cumulativeLevel (1 : V) = (1 : V) := by
  calc
    cumulativeLevel (1 : V) = ℘ (cumulativeLevel (0 : V)) := OpenTuring.SetTheory.Rank.level_succ (⊥ : Ordinal V)
    _ = 1 := by rw [level_zero, power_empty, one_def']

private theorem level_two : cumulativeLevel (2 : V) = (2 : V) := by
  calc
    cumulativeLevel (2 : V) = ℘ (cumulativeLevel (1 : V)) := OpenTuring.SetTheory.Rank.level_succ (⊥ : Ordinal V).succ
    _ = 2 := by
      rw [level_one]
      apply mem_ext_iff.mpr
      intro x
      rw [mem_power_iff, mem_two_iff]
      constructor
      · intro sub
        by_cases atZero : (0 : V) ∈ x
        · right
          exact mem_ext_iff.mpr fun z => ⟨sub z, fun inside => (mem_one_iff.mp inside).symm ▸ atZero⟩
        · left
          refine mem_ext_iff.mpr fun z => ⟨fun inside => ?_, fun empty => (not_mem_empty (SetTheory.zero_def (V := V) ▸ empty)).elim⟩
          exact (atZero ((mem_one_iff.mp (sub z inside)) ▸ inside)).elim
      · rintro (rfl | rfl)
        · exact fun z inside => (not_mem_empty (SetTheory.zero_def (V := V) ▸ inside)).elim
        · exact subset_refl _

private noncomputable def starterPoints : Fin 4 → V := ![0, 1, {1}, 2]

private theorem starterPoints_injective : Function.Injective (starterPoints (V := V)) := by
  have zeroSingleton : (0 : V) ≠ ({1} : V) := by
    intro eq
    have inside : (1 : V) ∈ ({1} : V) := mem_singleton_iff.mpr rfl
    rw [← eq, SetTheory.zero_def] at inside
    exact not_mem_empty inside
  have zeroTwo : (0 : V) ≠ (2 : V) := by
    intro eq
    exact mem_irrefl (0 : V) (eq.symm ▸ (mem_two_iff (0 : V)).mpr (.inl rfl))
  have oneSingleton : (1 : V) ≠ ({1} : V) := by
    intro eq
    have contained : (0 : V) ∈ ({1} : V) := eq ▸ SetTheory.zero_mem_one
    exact SetTheory.zero_ne_one (mem_singleton_iff.mp contained)
  have oneTwo : (1 : V) ≠ (2 : V) := by
    intro eq
    exact mem_irrefl (1 : V) (eq.symm ▸ (mem_two_iff (1 : V)).mpr (.inr rfl))
  have singletonTwo : ({1} : V) ≠ (2 : V) := by
    intro eq
    have contained : (0 : V) ∈ ({1} : V) := eq.symm ▸ (mem_two_iff (0 : V)).mpr (.inl rfl)
    exact SetTheory.zero_ne_one (mem_singleton_iff.mp contained)
  intro i k same
  fin_cases i <;> fin_cases k <;>
    simp_all [starterPoints, zeroSingleton.symm, zeroTwo.symm,
      oneSingleton.symm, oneTwo.symm, singletonTwo.symm]

private theorem starterPoints_mem (i : Fin 4) :
    starterPoints (V := V) i ∈ cumulativeLevel ((⊥ : Ordinal V).succ.succ.succ : V) := by
  rw [OpenTuring.SetTheory.Rank.level_succ, show cumulativeLevel ((⊥ : Ordinal V).succ.succ : V) = (2 : V) from level_two,
    mem_power_iff]
  fin_cases i <;> simp [starterPoints, zero_def, one_def, mem_two_iff, subset_def]

private theorem Witness.two_level_fixed {D j U C : V} (w : Witness D j U C) (shape : D = (2 : V)) : False := by
  obtain ⟨f, code, p, moved⟩ := w.moved_map OpenTuring.SetTheory.Coding.FoundationOperations.setOperations
  have member (x : Point D) : x.val = 0 ∨ x.val = 1 := (mem_two_iff x.val).mp (shape ▸ x.property)
  let z : Point D := ⟨0, shape.symm ▸ (mem_two_iff (0 : V)).mpr (.inl rfl)⟩
  let o : Point D := ⟨1, shape.symm ▸ (mem_two_iff (1 : V)).mpr (.inr rfl)⟩
  have positive := (Trace.atom (C := C) w.truth z o).transfer w.identity code zero_mem_one
  have fixedOne : f o = o := by
    apply Subtype.ext
    apply (member (f o)).resolve_left
    intro eq
    rw [eq, SetTheory.zero_def] at positive
    exact not_mem_empty positive
  have fixedZero : f z = z := by
    apply Subtype.ext
    apply (member (f z)).resolve_right
    intro eq
    rw [fixedOne] at positive
    change (f z).val ∈ (1 : V) at positive
    rw [eq] at positive
    exact mem_irrefl (1 : V) positive
  exact moved ((member p).elim (fun eq => (Subtype.ext eq : p = z).symm ▸ fixedZero)
    (fun eq => (Subtype.ext eq : p = o).symm ▸ fixedOne))

theorem Witness.rank_not_finite {D j U C : V} (w : Witness D j U C) (α : Ordinal V)
    (shape : D = cumulativeLevel (α : V)) : (α : V) ∉ (ω : V) := by
  let three := (⊥ : Ordinal V).succ.succ.succ
  by_cases large : three ≤ α
  · let labels : Fin 4 ↪ Point D :=
      ⟨fun i => ⟨starterPoints i, shape.symm ▸ cumulativeLevel_mono large _ (starterPoints_mem i)⟩,
        fun _ _ eq => starterPoints_injective (congrArg Subtype.val eq)⟩
    exact w.no_finite_level α shape labels
  have small : (α : V) ∈ SetTheory.succ (2 : V) := lt_of_not_ge large
  obtain htwo | hlow := mem_succ_iff.mp small
  · exact (w.two_level_fixed (shape.trans ((congrArg cumulativeLevel htwo).trans level_two))).elim
  obtain ⟨f, _, x, moved⟩ := w.moved_map OpenTuring.SetTheory.Coding.FoundationOperations.setOperations
  obtain hzero | hone := (mem_two_iff (α : V)).mp hlow
  · have empty : D = (∅ : V) := shape.trans ((congrArg (cumulativeLevel (V := V)) hzero).trans level_zero)
    have contained := (congrArg (fun set : V => x.val ∈ set) empty).mp x.property
    exact (not_mem_empty contained).elim
  · have singleton := shape.trans ((congrArg cumulativeLevel hone).trans level_one)
    have only (p : Point D) : p.val = 0 := mem_one_iff.mp (singleton ▸ p.property)
    exact (moved (Subtype.ext ((only (f x)).trans (only x).symm))).elim

end OpenTuring.SetTheory.RankStatement
