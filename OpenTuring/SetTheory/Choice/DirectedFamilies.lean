/-
Copyright (c) 2026 James Chang

Use of this source code is governed by an MIT-style license that can be
found in the LICENSE file at the root of this repository.

SPDX-License-Identifier: MIT
-/
module
public import OpenTuring.SetTheory.Choice.FoundationPaths
public import OpenTuring.SetTheory.Choice.FromChoice

/-! Directed families characterize pointed dependent choice in ZF. -/
@[expose] public section
namespace OpenTuring.SetTheory.Choice
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory

section
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

/-- Every starting member of a serial family of growing sets lies in a directed subfamily. -/
def DirectedChoice (V : Type*) [SetStructure V] : Prop :=
  ∀ T a : V, (∀ x ∈ T, ∃ y ∈ T, x ∈ y ∧ x ⊆ y) → a ∈ T →
    ∃ B, a ∈ B ∧ B ⊆ T ∧ ∀ p ∈ B, ∀ q ∈ B, ∃ h ∈ B, p ∈ h ∧ q ∈ h

def directedSentence : SetTheorySentence :=
  “∀ T a, (∀ x ∈ T, ∃ y ∈ T, x ∈ y ∧ x ⊆ y) → a ∈ T →
    ∃ B, a ∈ B ∧ B ⊆ T ∧ ∀ p ∈ B, ∀ q ∈ B, ∃ h ∈ B, p ∈ h ∧ q ∈ h”

omit [V↓[ℒₛₑₜ] ⊧* 𝗭] in
theorem models_iff_directed : V↓[ℒₛₑₜ] ⊧ directedSentence ↔ DirectedChoice V := by
  simp [directedSentence, models_iff, DirectedChoice, subset_def]

/-- A selected internal ω-chain has a directed range. -/
theorem directed_of_pointed (dc : PointedDC V) : DirectedChoice V := by
  intro T a serial first
  obtain ⟨r, spec⟩ := separation_exists (T ×ˢ T)
    (fun z => ∃ x y, z = ⟨x,y⟩ₖ ∧ x ∈ y ∧ x ⊆ y) (by definability)
  have edge (x y : V) : ⟨x,y⟩ₖ ∈ r ↔ x ∈ T ∧ y ∈ T ∧ x ∈ y ∧ x ⊆ y := by
    rw [spec]
    simp only [kpair_mem_iff, kpair_iff]
    constructor
    · rintro ⟨⟨xt,yt⟩,u,v,⟨rfl,rfl⟩,xy,sub⟩; exact ⟨xt,yt,xy,sub⟩
    · rintro ⟨xt,yt,xy,sub⟩; exact ⟨⟨xt,yt⟩,x,y,⟨rfl,rfl⟩,xy,sub⟩
  obtain ⟨c, fn, start, chain⟩ := dc r T a (fun p hp => ((spec p).mp hp).1) first (by
    intro x hx
    obtain ⟨y,hy,xy,sub⟩ := serial x hx
    exact ⟨y,hy,(edge x y).mpr ⟨hx,hy,xy,sub⟩⟩)
  have ascending : ∀ n ∈ (ω : V), ∀ m ∈ n, ∀ x y,
      ⟨m,x⟩ₖ ∈ c → ⟨n,y⟩ₖ ∈ c → x ∈ y := by
    apply naturalNumber_induction
    · definability
    · intro m hm; simp [zero_def] at hm
    · intro n hn ih m hm x y xm ny
      obtain ⟨z,_,nz⟩ := exists_of_mem_function fn n hn
      have link := (edge z y).mp (chain n hn z y nz ny)
      rcases mem_succ_iff.mp hm with rfl|hm
      · letI := IsFunction.of_mem fn
        exact (IsFunction.unique xm nz) ▸ link.2.2.1
      · exact link.2.2.2 x (ih m hm x z xm nz)
  refine ⟨range c,mem_range_iff.mpr ⟨0,start⟩,range_subset_of_mem_function fn,?_⟩
  intro x hx y hy
  obtain ⟨m,hitx⟩ := mem_range_iff.mp hx
  obtain ⟨n,hity⟩ := mem_range_iff.mp hy
  have hm := (mem_of_mem_functions fn hitx).1
  have hn := (mem_of_mem_functions fn hity).1
  have above (k : V) (hk : k ∈ (ω : V)) (mk : m ∈ k) (nk : n ∈ k) :
      ∃ h ∈ range c, x ∈ h ∧ y ∈ h := by
    obtain ⟨h,_,hit⟩ := exists_of_mem_function fn k hk
    exact ⟨h,mem_range_iff.mpr ⟨k,hit⟩,ascending k hk m mk x h hitx hit,
      ascending k hk n nk y h hity hit⟩
  rcases IsOrdinal.ω.trichotomy m hm n hn with lt|rfl|gt
  · exact above _ (ω_succ_closed hn) (mem_succ_iff.mpr (.inr lt)) (mem_succ_self _)
  · exact above _ (ω_succ_closed hm) (mem_succ_self _) (mem_succ_self _)
  · exact above _ (ω_succ_closed hm) (mem_succ_self _) (mem_succ_iff.mpr (.inr gt))

end

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

attribute [local irreducible] prefixCode FinitePath

set_option maxHeartbeats 1000000 in
/-- A directed family of internally finite pointed paths gives a single
path on the model's natural numbers. -/
theorem pointed_of_directed (choice : DirectedChoice V) : PointedDC V := by
  intro r X a _ start serial
  let P := sep (℘ ((ω : V) ×ˢ X)) (FinitePath r X a) (finitePath_definable r X a)
  have paths (s : V) : s ∈ P ↔ FinitePath r X a s := by
    simp only [P, mem_sep_iff, mem_power_iff]
    exact ⟨And.right, fun h => ⟨h.graph_subset, h⟩⟩
  let T := repl prefixCode prefixCode_definable P
  have codes (p : V) : p ∈ T ↔ ∃ s ∈ P, p = prefixCode s := repl_spec _
  let initial : V := {⟨0, a⟩ₖ}
  have first : initial ∈ P := (paths _).mpr (FinitePath.initial start)
  have extend (p : V) (hp : p ∈ T) : ∃ q ∈ T, p ∈ q ∧ p ⊆ q := by
    obtain ⟨s, hs, rfl⟩ := (codes p).mp hp
    obtain ⟨t, ht, edge, subset⟩ := ((paths s).mp hs).step serial
    exact ⟨prefixCode t, (codes _).mpr ⟨t, (paths t).mpr ht, rfl⟩, edge, subset⟩
  obtain ⟨B, begins, within, directed⟩ :=
    choice T (prefixCode initial) extend ((codes _).mpr ⟨initial, first, rfl⟩)
  let A := sep P (fun s => prefixCode s ∈ B) (by have := prefixCode_definable (V := V); definability)
  have family (s : V) : s ∈ A ↔ s ∈ P ∧ prefixCode s ∈ B := by
    simp only [A, mem_sep_iff]
  have valid {s : V} (hs : s ∈ A) : FinitePath r X a s := (paths s).mp ((family s).mp hs).1
  have initialA : initial ∈ A := (family _).mpr ⟨first, begins⟩
  have common {s t : V} (hs : s ∈ A) (ht : t ∈ A) :
      ∃ h ∈ A, s ⊆ h ∧ t ⊆ h ∧ domain s ∈ domain h ∧ domain t ∈ domain h := by
    obtain ⟨p, hp, sp, tp⟩ :=
      directed (prefixCode s) ((family s).mp hs).2 (prefixCode t) ((family t).mp ht).2
    obtain ⟨h, hh, rfl⟩ := (codes p).mp (within p hp)
    have hPath := (paths h).mp hh
    have : IsFunction s := (valid hs).function
    have : IsFunction t := (valid ht).function
    have : IsFunction h := hPath.function
    have extendsS := prefixCode_mem_extension (valid hs).finite hPath.finite sp
    have extendsT := prefixCode_mem_extension (valid ht).finite hPath.finite tp
    exact ⟨h, (family h).mpr ⟨hh, hp⟩, extendsS.1, extendsT.1, extendsS.2.1, extendsT.2.1⟩
  have long : ∀ n ∈ (ω : V), ∃ s ∈ A, n ∈ domain s := by
    have longDef : ℒₛₑₜ-predicate[V] (fun n => ∃ s ∈ A, n ∈ domain s) := by
      apply Definable.exs
      exact (DefinableRel.comp (P := Membership.mem) (DefinableFunction.const A)
        (DefinableFunction.projection 0)).and
        (DefinableRel.comp (P := Membership.mem)
          (DefinableFunction₁.comp (F := domain) (DefinableFunction.projection 0))
          (DefinableFunction.projection 1))
    apply naturalNumber_induction (P := fun n => ∃ s ∈ A, n ∈ domain s) longDef
    · exact ⟨initial, initialA, mem_domain_iff.mpr ⟨a, by simp [initial]⟩⟩
    · intro n hn ih
      obtain ⟨s, hs, ns⟩ := ih
      obtain ⟨t, ht, _, _, st, _⟩ := common hs hs
      let : IsOrdinal (domain s) := IsOrdinal.nat (valid hs).finite
      let : IsOrdinal n := IsOrdinal.nat hn
      let : IsOrdinal (succ n) := IsOrdinal.succ
      have le : succ n ⊆ domain s := by
        intro i hi
        rcases mem_succ_iff.mp hi with rfl | inN
        · exact ns
        · exact (IsOrdinal.nat (valid hs).finite).transitive n ns i inN
      refine ⟨t, ht, ?_⟩
      rcases IsOrdinal.subset_iff.mp le with eq | before
      · exact eq.symm ▸ st
      · exact (IsOrdinal.nat (valid ht).finite).transitive _ st _ before
  let c := ⋃ˢ A
  have bounded : c ⊆ (ω : V) ×ˢ X := by
    intro p hp
    obtain ⟨s, hs, entry⟩ := mem_sUnion_iff.mp hp
    exact (valid hs).graph_subset p entry
  have functional : c ∈ X ^ (ω : V) := by
    apply mem_function.intro bounded
    intro n hn
    obtain ⟨s, hs, atS⟩ := long n hn
    obtain ⟨x, sx⟩ := mem_domain_iff.mp atS
    refine ⟨x, mem_sUnion_iff.mpr ⟨s, hs, sx⟩, ?_⟩
    intro y hy
    obtain ⟨t, ht, ty⟩ := mem_sUnion_iff.mp hy
    obtain ⟨h, hh, sh, th, _, _⟩ := common hs ht
    exact IsFunction.unique (hf := (valid hh).function) (th _ ty) (sh _ sx)
  refine ⟨c, functional, mem_sUnion_iff.mpr ⟨initial, initialA, by simp [initial]⟩, ?_⟩
  intro n _ x y nx ny
  obtain ⟨s, hs, sx⟩ := mem_sUnion_iff.mp nx
  obtain ⟨t, ht, ty⟩ := mem_sUnion_iff.mp ny
  obtain ⟨h, hh, sh, th, _, _⟩ := common hs ht
  have pathH := valid hh
  unfold FinitePath at pathH
  obtain ⟨m, hm, fn, _, chain⟩ := pathH
  have next : succ n ∈ succ m := (mem_of_mem_functions fn (th _ ty)).1
  have nBelow : n ∈ m := by
    rcases mem_succ_iff.mp next with eq | before
    · exact eq ▸ mem_succ_self n
    · exact (IsOrdinal.nat hm).transitive _ before n (mem_succ_self _)
  exact chain n nBelow x y (sh _ sx) (th _ ty)

theorem directed_iff_pointed : DirectedChoice V ↔ PointedDC V :=
  ⟨pointed_of_directed, directed_of_pointed⟩

end OpenTuring.SetTheory.Choice
