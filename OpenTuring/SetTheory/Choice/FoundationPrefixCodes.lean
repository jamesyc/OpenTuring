/-
Copyright (c) 2026 James Chang

Use of this source code is governed by an MIT-style license that can be
found in the LICENSE file at the root of this repository.

SPDX-License-Identifier: MIT
-/
module
public import Foundation.FirstOrder.SetTheory.NaturalNumberRec
public import OpenTuring.SetTheory.Graphs.FoundationSyntax

/-! Set codes for finite graph prefixes with strict extension represented by membership. -/
@[expose] public section

namespace OpenTuring.SetTheory.Choice

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open scoped FFL.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

noncomputable def prefixTag (s : V) : V := ⟨∅, s⟩ₖ
@[definability] theorem prefixTag_definable : ℒₛₑₜ-function₁[V] (prefixTag : V → V) := by
  unfold prefixTag
  definability

def prefixBlueprint : NaturalNumberRec.Blueprint 1 where
  zero := f“y s. y = !insert.dfn (!kpair.dfn (!isEmpty) (!isEmpty)) (!singleton.dfn (!isEmpty))”
  succ := f“y p n s. y = !insert.dfn (!kpair.dfn (!isEmpty) (!restrict.dfn s (!succ.dfn n))) (!insert.dfn p p)”

noncomputable def prefixRec : NaturalNumberRec.Construction V prefixBlueprint where
  zero := fun _ => insert (prefixTag ∅) {∅}
  succ := fun v n p => insert (prefixTag (restrict (v 0) (succ n))) (insert p p)
  zero_defined := ⟨fun _ => by simp [prefixBlueprint, prefixTag, insert.defined.iff, singleton.defined.iff]⟩
  succ_defined := ⟨fun _ => by simp [prefixBlueprint, prefixTag, insert.defined.iff, restrict.defined.iff, succ.defined.iff]⟩

noncomputable def codeAt (n s : V) : V := prefixRec.result ![s] n

@[definability] private theorem codeAt_definable : ℒₛₑₜ-function₂[V] (codeAt : V → V → V) := by
  have h := (prefixRec (V := V)).result_definable
  refine h.of_iff fun v => ?_
  have param : (fun x : Fin 1 => v x.succ.succ) = ![v 2] := funext fun i => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl
  simp only [codeAt, param]
  rfl

private theorem codeAt_zero (s : V) : codeAt 0 s = insert (prefixTag ∅) {∅} :=
  by simp [codeAt, prefixRec]

private theorem codeAt_succ {n : V} (hn : n ∈ (ω : V)) (s : V) :
    codeAt (succ n) s = insert (prefixTag (restrict s (succ n))) (insert (codeAt n s) (codeAt n s)) :=
  by simpa [codeAt, prefixRec] using (prefixRec (V := V)).result_succ ![s] hn

attribute [local irreducible] codeAt

private theorem codeAt_read (s : V) : ∀ n ∈ (ω : V), ∀ p : V, p ∈ codeAt n s ↔
    p = ∅ ∨ (∃ i ∈ succ n, p = prefixTag (restrict s i)) ∨ ∃ i ∈ n, p = codeAt i s := by
  apply naturalNumber_induction
  · apply Language.Definable.all
    apply Language.Definable.biconditional
    · let := codeAt_definable (V := V)
      exact DefinableRel.comp (P := Membership.mem)
        (DefinableFunction₂.comp (F := codeAt) (DefinableFunction.projection 1) (DefinableFunction.const s))
        (DefinableFunction.projection 0)
    · apply Language.Definable.or
      · definability
      · apply Language.Definable.or
        · apply Language.Definable.exs
          apply Language.Definable.and <;> definability
        · apply Language.Definable.exs
          apply Language.Definable.and
          · definability
          · let := codeAt_definable (V := V)
            exact DefinableRel.comp (P := Eq) (DefinableFunction.projection 1)
              (DefinableFunction₂.comp (F := codeAt) (DefinableFunction.projection 0) (DefinableFunction.const s))
  · intro p
    rw [codeAt_zero]
    simp [zero_def, mem_succ_iff, or_comm]
  · intro n hn ih p
    rw [codeAt_succ hn, mem_insert, mem_insert, ih]
    constructor
    · rintro (tag | prior | empty | readTag | readCode)
      · exact .inr (.inl ⟨_, mem_succ_self _, tag⟩)
      · exact .inr (.inr ⟨_, mem_succ_self _, prior⟩)
      · exact .inl empty
      · obtain ⟨i, hi, eq⟩ := readTag
        exact .inr (.inl ⟨i, mem_succ_iff.mpr (.inr hi), eq⟩)
      · obtain ⟨i, hi, eq⟩ := readCode
        exact .inr (.inr ⟨i, mem_succ_iff.mpr (.inr hi), eq⟩)
    · rintro (empty | ⟨i, hi, eq⟩ | ⟨i, hi, eq⟩)
      · exact .inr (.inr (.inl empty))
      · rcases mem_succ_iff.mp hi with rfl | before
        · exact .inl eq
        · exact .inr (.inr (.inr (.inl ⟨i, before, eq⟩)))
      · rcases mem_succ_iff.mp hi with rfl | before
        · exact .inr (.inl eq)
        · exact .inr (.inr (.inr (.inr ⟨i, before, eq⟩)))

private theorem tag_not_empty (s : V) : prefixTag s ≠ ∅ := by
  intro eq
  exact not_mem_empty (eq ▸ (show ({∅} : V) ∈ prefixTag s by simp [prefixTag, kpair]))

private theorem empty_not_tag (s : V) : (∅ : V) ∉ prefixTag s := by
  simp [prefixTag, kpair, mem_insert, mem_singleton_iff]
  constructor
  · intro h
    exact not_mem_empty ((congrArg (fun z : V => (∅ : V) ∈ z) h).mpr (by simp))
  · intro h
    exact not_mem_empty ((congrArg (fun z : V => (∅ : V) ∈ z) h).mpr (by simp))

private theorem tag_ne_codeAt {n : V} (hn : n ∈ (ω : V)) (r s : V) : prefixTag r ≠ codeAt n s := by
  intro eq
  exact empty_not_tag r (eq.symm ▸ (codeAt_read s n hn ∅).mpr (.inl rfl))

private theorem codeAt_not_empty {n : V} (hn : n ∈ (ω : V)) (s : V) : codeAt n s ≠ ∅ := by
  intro eq
  exact not_mem_empty (eq ▸ (codeAt_read s n hn ∅).mpr (.inl rfl))

private theorem tag_mem_codeAt {n : V} (hn : n ∈ (ω : V)) (r s : V) :
    prefixTag r ∈ codeAt n s ↔ ∃ i ∈ succ n, r = restrict s i := by
  rw [codeAt_read s n hn]
  constructor
  · rintro (zero | ⟨i, hi, eq⟩ | ⟨i, hi, eq⟩)
    · exact (tag_not_empty _ zero).elim
    · exact ⟨i, hi, (kpair_inj eq).2⟩
    · exact (tag_ne_codeAt (IsOrdinal.ω.transitive _ hn _ hi) r s eq).elim
  · rintro ⟨i, hi, eq⟩
    exact .inr (.inl ⟨i, hi, congrArg prefixTag eq⟩)

private theorem code_mem_codeAt {n m : V} (hn : n ∈ (ω : V)) (hm : m ∈ (ω : V)) (s t : V) :
    codeAt n s ∈ codeAt m t ↔ ∃ i ∈ m, codeAt n s = codeAt i t := by
  rw [codeAt_read t m hm]
  simp [codeAt_not_empty hn, fun i => (tag_ne_codeAt hn (restrict t i) s).symm]

private theorem codeAt_congr : ∀ n ∈ (ω : V), ∀ s t : V,
    (∀ i ∈ succ n, restrict s i = restrict t i) → codeAt n s = codeAt n t := by
  apply naturalNumber_induction
  · apply Language.Definable.all
    apply Language.Definable.all
    apply Language.Definable.imp
    · apply Language.Definable.all
      apply Language.Definable.imp <;> definability
    · let := codeAt_definable (V := V)
      exact DefinableRel.comp (P := Eq)
        (DefinableFunction₂.comp (F := codeAt) (DefinableFunction.projection 2) (DefinableFunction.projection 1))
        (DefinableFunction₂.comp (F := codeAt) (DefinableFunction.projection 2) (DefinableFunction.projection 0))
  · intro s t _
    rw [codeAt_zero, codeAt_zero]
  · intro n hn ih s t agrees
    rw [codeAt_succ hn, codeAt_succ hn, agrees _ (mem_succ_self _)]
    rw [ih s t (fun i hi => mem_succ_iff.mpr (.inr hi) |> agrees i)]

private theorem codeAt_restrict {n m : V} (hn : n ∈ (ω : V)) (included : n ⊆ m) (s : V) :
    codeAt n (restrict s m) = codeAt n s := by
  apply codeAt_congr n hn
  intro i hi
  apply restrict_restrict_of_subset
  rcases mem_succ_iff.mp hi with rfl | lower
  · exact included
  · exact subset_trans ((IsOrdinal.nat hn).transitive i lower) included

noncomputable def prefixCode (s : V) : V := codeAt (domain s) s

@[definability] theorem prefixCode_definable : ℒₛₑₜ-function₁[V] (prefixCode : V → V) := by
  have := codeAt_definable (V := V)
  unfold prefixCode
  definability

private theorem prefix_own_tag {s : V} [IsFunction s] (finite : domain s ∈ (ω : V)) :
    prefixTag s ∈ prefixCode s :=
  (tag_mem_codeAt finite s s).mpr ⟨domain s, mem_succ_self _, (IsFunction.restrict_eq_self s _ (subset_refl _)).symm⟩

private theorem prefixCode_inj {s t : V} [IsFunction s] [IsFunction t]
    (sn : domain s ∈ (ω : V)) (tn : domain t ∈ (ω : V)) (same : prefixCode s = prefixCode t) : s = t := by
  have st : prefixTag s ∈ prefixCode t := same ▸ prefix_own_tag sn
  have ts : prefixTag t ∈ prefixCode s := same.symm ▸ prefix_own_tag tn
  have st := (tag_mem_codeAt tn s t).mp st
  have ts := (tag_mem_codeAt sn t s).mp ts
  obtain ⟨i, _, si⟩ := st
  obtain ⟨j, _, tj⟩ := ts
  exact subset_antisymm (si.symm ▸ restrict_subset t i) (tj.symm ▸ restrict_subset s j)

private theorem domain_prefix {t i : V} (tn : domain t ∈ (ω : V)) (hi : i ∈ domain t) :
    domain (restrict t i) = i := by
  rw [domain_restrict_eq, inter_eq_right_of_subset ((IsOrdinal.nat tn).transitive i hi)]

private theorem prefixCode_restrict {t i : V} (tn : domain t ∈ (ω : V)) (hi : i ∈ domain t) :
    prefixCode (restrict t i) = codeAt i t := by
  unfold prefixCode
  rw [domain_prefix tn hi]
  exact codeAt_restrict (IsOrdinal.ω.transitive _ tn _ hi) (subset_refl _) t

theorem prefixCode_mem {s t : V} [IsFunction s] [IsFunction t]
    (sn : domain s ∈ (ω : V)) (tn : domain t ∈ (ω : V)) :
    prefixCode s ∈ prefixCode t ↔ ∃ i ∈ domain t, s = restrict t i := by
  unfold prefixCode
  rw [code_mem_codeAt sn tn]
  constructor
  · rintro ⟨i, hi, eq⟩
    have fin : domain (restrict t i) ∈ (ω : V) :=
      (domain_prefix tn hi).symm ▸ IsOrdinal.ω.transitive _ tn _ hi
    exact ⟨i, hi, prefixCode_inj sn fin (eq.trans (prefixCode_restrict tn hi).symm)⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, prefixCode_restrict tn hi⟩

theorem prefixCode_mem_extension {s t : V} [IsFunction s] [IsFunction t]
    (sn : domain s ∈ (ω : V)) (tn : domain t ∈ (ω : V)) (h : prefixCode s ∈ prefixCode t) :
    s ⊆ t ∧ domain s ∈ domain t ∧ prefixCode s ⊆ prefixCode t := by
  obtain ⟨i, hi, rfl⟩ := (prefixCode_mem sn tn).mp h
  refine ⟨restrict_subset _ _, (domain_prefix tn hi).symm ▸ hi, ?_⟩
  rw [prefixCode_restrict tn hi]
  have small : i ∈ (ω : V) := IsOrdinal.ω.transitive _ tn _ hi
  intro p hp
  apply (codeAt_read t _ tn _).mpr
  rcases (codeAt_read t i small p).mp hp with zero | ⟨j, hj, tag⟩ | ⟨j, hj, code⟩
  · exact .inl zero
  · have ji := (mem_succ_iff.mp hj).elim (fun eq => eq ▸ hi) ((IsOrdinal.nat tn).transitive _ hi _)
    exact .inr (.inl ⟨j, mem_succ_iff.mpr (.inr ji), tag⟩)
  · exact .inr (.inr ⟨j, (IsOrdinal.nat tn).transitive _ hi _ hj, code⟩)

end OpenTuring.SetTheory.Choice
