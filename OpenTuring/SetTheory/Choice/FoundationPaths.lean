/-
Copyright (c) 2026 James Chang

Use of this source code is governed by an MIT-style license that can be
found in the LICENSE file at the root of this repository.

SPDX-License-Identifier: MIT
-/
module
public import Foundation.FirstOrder.SetTheory.ZF.ZF
public import OpenTuring.SetTheory.Choice.FoundationPrefixCodes

/-! Finite pointed paths through a serial relation in a Foundation model. -/
@[expose] public section

namespace OpenTuring.SetTheory.Choice

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def FinitePath (r X a s : V) : Prop :=
  ∃ n ∈ (ω : V), s ∈ X ^ succ n ∧ ⟨0, a⟩ₖ ∈ s ∧
    ∀ i ∈ n, ∀ x y, ⟨i, x⟩ₖ ∈ s → ⟨succ i, y⟩ₖ ∈ s → ⟨x, y⟩ₖ ∈ r

@[definability] theorem finitePath_definable (r X a : V) : ℒₛₑₜ-predicate[V] (FinitePath r X a) := by
  unfold FinitePath
  definability

theorem FinitePath.function {r X a s : V} (h : FinitePath r X a s) : IsFunction s := by
  obtain ⟨n, _, fn, _⟩ := h
  exact IsFunction.of_mem fn

theorem FinitePath.finite {r X a s : V} (h : FinitePath r X a s) : domain s ∈ (ω : V) := by
  obtain ⟨n, hn, fn, _⟩ := h
  rw [domain_eq_of_mem_function fn]
  exact ω_succ_closed hn

theorem FinitePath.graph_subset {r X a s : V} (h : FinitePath r X a s) : s ⊆ (ω : V) ×ˢ X := by
  obtain ⟨n, hn, fn, _⟩ := h
  intro p hp
  obtain ⟨i, hi, y, hy, rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function fn p hp)
  exact mem_prod_iff.mpr ⟨i, IsOrdinal.ω.transitive _ (ω_succ_closed hn) _ hi, y, hy, rfl⟩

theorem FinitePath.initial {r X a : V} (ha : a ∈ X) : FinitePath r X a ({⟨0, a⟩ₖ} : V) := by
  refine ⟨0, zero_mem_ω, mem_function.intro ?_ ?_, by simp, ?_⟩
  · intro p hp
    obtain rfl := mem_singleton_iff.mp hp
    exact mem_prod_iff.mpr ⟨0, mem_succ_self _, a, ha, rfl⟩
  · intro x hx
    have hx0 : x = 0 := by simpa [mem_succ_iff, zero_def] using hx
    subst x
    exact ⟨a, by simp, fun y hy => (kpair_inj (mem_singleton_iff.mp hy)).2⟩
  · intro i hi; simp [zero_def] at hi

theorem FinitePath.step {r X a s : V} (h : FinitePath r X a s)
    (serial : ∀ x ∈ X, ∃ y ∈ X, ⟨x, y⟩ₖ ∈ r) :
    ∃ t, FinitePath r X a t ∧ prefixCode s ∈ prefixCode t ∧ prefixCode s ⊆ prefixCode t := by
  obtain ⟨n, hn, fn, first, chain⟩ := h
  let m := succ n
  have hm : m ∈ (ω : V) := ω_succ_closed hn
  obtain ⟨x, hx, entry⟩ := exists_of_mem_function fn n (mem_succ_self _)
  obtain ⟨y, hy, related⟩ := serial x hx
  let t := insert ⟨m, y⟩ₖ s
  have sub : s ⊆ t := fun p hp => mem_insert.mpr (.inr hp)
  have oldIndex {i u : V} (hi : ⟨i,u⟩ₖ ∈ s) : i ∈ m := (mem_of_mem_functions fn hi).1
  have reads {i u : V} (hi : i ∈ m) (e : ⟨i,u⟩ₖ ∈ t) : ⟨i,u⟩ₖ ∈ s := by
    rcases mem_insert.mp e with added | old
    · exact (mem_irrefl m ((kpair_inj added).1 ▸ hi)).elim
    · exact old
  have fnT : t ∈ X ^ succ m := by
    apply mem_function.intro
    · intro p hp
      rcases mem_insert.mp hp with rfl | old
      · exact mem_prod_iff.mpr ⟨m, mem_succ_self _, y, hy, rfl⟩
      · obtain ⟨i, hi, u, hu, rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function fn p old)
        exact mem_prod_iff.mpr ⟨i, mem_succ_iff.mpr (.inr hi), u, hu, rfl⟩
    · intro i hi
      rcases mem_succ_iff.mp hi with rfl | before
      · refine ⟨y, mem_insert.mpr (.inl rfl), fun u hu => ?_⟩
        rcases mem_insert.mp hu with e | old
        · exact (kpair_inj e).2
        · exact (mem_irrefl _ (oldIndex old)).elim
      · obtain ⟨u, hu, unique⟩ := exists_unique_of_mem_function fn i before
        exact ⟨u, sub _ hu, fun v hv => unique v (reads before hv)⟩
  have pathT : FinitePath r X a t := by
    refine ⟨m, hm, fnT, sub _ first, ?_⟩
    intro i hi u v eu ev
    have eOld := reads hi eu
    rcases mem_succ_iff.mp hi with rfl | earlier
    · have ue : u = x := (exists_unique_of_mem_function fn _ (mem_succ_self _)).unique eOld entry
      have ve : v = y := (exists_unique_of_mem_function fnT _ (mem_succ_self _)).unique ev (mem_insert.mpr (.inl rfl))
      simpa only [ue, ve] using related
    · let : IsOrdinal n := IsOrdinal.nat hn
      let : IsOrdinal i := IsOrdinal.of_mem earlier
      let : IsOrdinal (succ i) := IsOrdinal.succ
      have included : succ i ⊆ n := by
        intro j hj
        exact (mem_succ_iff.mp hj).elim (fun eq => eq.symm ▸ earlier) ((IsOrdinal.nat hn).transitive i earlier j)
      have next : succ i ∈ m := mem_succ_iff.mpr (IsOrdinal.subset_iff.mp included)
      exact chain i earlier u v eOld (reads next ev)
  have sEq : s = t ↾ m := by
    change s = (insert ⟨m, y⟩ₖ s : V) ↾ m
    rw [restrict_insert_kpair_eq_restrict_of_not_mem (mem_irrefl m)]
    have : IsFunction s := IsFunction.of_mem fn
    exact (IsFunction.restrict_eq_self s m (by rw [domain_eq_of_mem_function fn])).symm
  have : IsFunction s := IsFunction.of_mem fn
  have : IsFunction t := IsFunction.of_mem fnT
  have sn : domain s ∈ (ω : V) := (domain_eq_of_mem_function fn).symm ▸ hm
  have tn := pathT.finite
  have member : prefixCode s ∈ prefixCode t :=
    (prefixCode_mem sn tn).mpr ⟨m, (domain_eq_of_mem_function fnT).symm ▸ mem_succ_self _, sEq⟩
  exact ⟨t, pathT, member, (prefixCode_mem_extension sn tn member).2.2⟩

end OpenTuring.SetTheory.Choice
